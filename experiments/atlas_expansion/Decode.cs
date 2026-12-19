// Read local, previously acquired PCAP and Nasdaq ITCH 5.0 only.
// The fixed-width private rows are consumed by binary_tables.py.
using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Buffers.Binary;
using System.Text;
using System.Text.Json;

public static class AtlasDecoder {
    static int U2(byte[] b,int i) => BinaryPrimitives.ReadUInt16BigEndian(b.AsSpan(i,2));
    static uint U4(byte[] b,int i) => BinaryPrimitives.ReadUInt32BigEndian(b.AsSpan(i,4));
    static ulong U8(byte[] b,int i) => BinaryPrimitives.ReadUInt64BigEndian(b.AsSpan(i,8));
    static void Bump(Dictionary<string,long> c,string s) { c[s]=c.GetValueOrDefault(s)+1; }

    public static void Decode(string kind,string input,string target) {
        var counts=new Dictionary<string,long>();
        var data=target+".pending";
        using(var raw=File.OpenRead(input))
        using(var z=new GZipStream(raw,CompressionMode.Decompress))
        using(var reader=new BufferedStream(z,1<<20))
        using(var writer=new BinaryWriter(new BufferedStream(File.Create(data),1<<20))) {
            if(kind=="mawi") Packets(reader,writer,counts);
            else if(kind=="nasdaq") Orders(reader,writer,counts);
            else throw new ArgumentException(kind);
        }
        File.WriteAllText(target+".json",JsonSerializer.Serialize(counts));
        File.Move(data,target);
    }

    static void Packets(Stream s,BinaryWriter w,Dictionary<string,long> c) {
        var b=new byte[65536]; var pad=new byte[12];
        s.ReadExactly(b,0,24);
        if(BitConverter.ToUInt32(b,0)!=0xa1b2c3d4 || BitConverter.ToUInt32(b,20)!=1 ||
           BitConverter.ToUInt16(b,4)!=2 || BitConverter.ToUInt16(b,6)!=4) throw new InvalidDataException("Not Ethernet PCAP 2.4 LE us");
        uint snap=BitConverter.ToUInt32(b,16);
        long rows=0,kept=0;
        while(true) {
            int lead=s.ReadByte();if(lead<0) break;
            b[0]=(byte)lead;s.ReadExactly(b,1,15);
            rows++;
            long t=(long)BitConverter.ToUInt32(b,0)*1000000+BitConverter.ToUInt32(b,4);
            int len=BitConverter.ToInt32(b,8);uint wire=BitConverter.ToUInt32(b,12);
            if(len<0 || len>b.Length) throw new InvalidDataException("PCAP bounds");
            s.ReadExactly(b,0,len);
            if(len>snap) { Bump(c,"exceeds_snaplen"); continue; }
            if(len<14 || len>wire) { Bump(c,"bad_link"); continue; }
            int eth=U2(b,12),off=14;
            while((eth==0x8100 || eth==0x88a8) && off+4<=len) { eth=U2(b,off+2);off+=4; }
            int ip,addr,n,proto,pos;
            bool frag=false;
            if(eth==0x0800) {
                if(len<off+20 || (b[off]>>4)!=4 || (b[off]&15)<5) {Bump(c,"bad_ipv4");continue;}
                ip=4; addr=off+12;n=4;proto=b[off+9];pos=off+(b[off]&15)*4;
                frag=(U2(b,off+6)&8191)!=0;
            } else if(eth==0x86dd) {
                if(len<off+40 || (b[off]>>4)!=6) {Bump(c,"bad_ipv6");continue;}
                ip=6;addr=off+8;n=16;proto=b[off+6];pos=off+40;
                while(pos+8<=len && (proto==0 || proto==43 || proto==60 || proto==44)) {
                    int sz=proto==44 ? 8 : (b[pos+1]+1)*8;
                    if(proto==44 && (U2(b,pos+2)&65528)!=0) frag=true;
                    proto=b[pos];pos+=sz;
                    if(frag) break;
                }
            } else {Bump(c,"non_ip");continue;}
            bool ports=!frag && (proto==6 || proto==17) && pos+4<=len;
            bool tcp=ports && proto==6 && pos+14<=len;
            w.Write(t);w.Write(wire);w.Write((byte)ip);w.Write((byte)proto);
            if(n==4) w.Write(pad);w.Write(b,addr,n);
            if(n==4) w.Write(pad);w.Write(b,addr+n,n);
            w.Write((ushort)(ports ? U2(b,pos):0));w.Write((ushort)(ports ? U2(b,pos+2):0));
            w.Write((byte)(ports?1:0));w.Write((byte)(tcp?b[pos+13]:0));w.Write(tcp?U4(b,pos+4):0u);
            kept++;
        }
        c["raw"]=rows;c["kept"]=kept;
    }

    struct Order {public long start; public int stock; public uint remaining; public uint price; public byte side;}
    static void Orders(Stream s,BinaryWriter w,Dictionary<string,long> c) {
        var b=new byte[65536];var live=new Dictionary<ulong,Order>();
        var symbols=new Dictionary<int,string>();long rows=0,kept=0;
        var types=new Dictionary<char,int>{{'A',36},{'F',40},{'E',31},{'C',36},{'X',23},{'D',19},{'U',35},{'P',44},{'Q',40},{'B',19}};
        var names=new string[256];for(int i=0;i<256;i++)names[i]=((char)i).ToString();
        while(true) {
            int high=s.ReadByte();if(high<0)break;
            int low=s.ReadByte();if(low<0)throw new EndOfStreamException();
            int len=high*256+low;if(len<11)throw new InvalidDataException("ITCH framing");
            s.ReadExactly(b,0,len);rows++;
            char code=(char)b[0];Bump(c,names[b[0]]);
            int stock=U2(b,1);
            if(code=='R')symbols[stock]=Encoding.ASCII.GetString(b,11,8).Trim();
            if(!types.TryGetValue(code,out int expected))continue;
            if(expected!=len)throw new InvalidDataException("ITCH length "+code);
            long t=((long)U2(b,5)<<32)+U4(b,7);
            ulong id=U8(b,11),old=0,match=0,qty=0;
            bool linked=true;
            Order order=default;
            if(code=='A'||code=='F'||code=='U') {
                if(code=='U') {
                    old=id;id=U8(b,19);
                    linked=live.Remove(old,out order);
                    if(!linked)Bump(c,"missing_predecessor");
                    order.remaining=U4(b,27);order.price=U4(b,31);
                } else {
                    order.side=b[19]; order.remaining=U4(b,20);order.price=U4(b,32);
                }
                order.stock=stock;order.start=t;qty=order.remaining;
                if(!live.TryAdd(id,order))throw new InvalidDataException("Duplicate live order");
            } else if(code=='B'||code=='P'||code=='Q') {
                if(code=='P') {qty=U4(b,20);match=U8(b,36);order.price=U4(b,32);}
                else if(code=='Q') {qty=U8(b,11);match=U8(b,31);order.price=U4(b,27);}
                else match=id;
                id=0;linked=false;
            } else {
                linked=live.TryGetValue(id,out order);
                if(!linked)Bump(c,"missing_live_order");
                else {
                    if(order.stock!=stock)throw new InvalidDataException("Stock mismatch");
                    qty=code=='D'?order.remaining:U4(b,19);
                    if(qty>order.remaining)throw new InvalidDataException("Share underflow");
                    order.remaining-=(uint)qty;
                    if(order.remaining==0)live.Remove(id);else live[id]=order;
                }
                if(code=='E'||code=='C')match=U8(b,23);
            }
            w.Write(t);w.Write(rows);w.Write((ushort)stock);w.Write(b[0]);w.Write(id);w.Write(old);
            w.Write(match);w.Write(qty);w.Write(order.remaining);w.Write(order.price);w.Write(order.side);
            w.Write(linked?t-order.start:-1L);kept++;
        }
        c["raw"]=rows;c["kept"]=kept;c["open_at_end"]=live.Count;c["symbols"]=symbols.Count;
    }
}
