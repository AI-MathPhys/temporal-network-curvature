// RRC00 UPDATE subset of RFC 6396 and RFC 8050. No network I/O.
using System;
using System.IO;
using System.IO.Compression;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Text.Json;

public static class AtlasMrt {
    static int U2(byte[] b,int k)=>BinaryPrimitives.ReadUInt16BigEndian(b.AsSpan(k,2));
    static uint U4(byte[] b,int k)=>BinaryPrimitives.ReadUInt32BigEndian(b.AsSpan(k,4));
    static void Inc(Dictionary<string,long> d,string k){d[k]=d.GetValueOrDefault(k)+1;}
    static int Count(byte[] b,int pos,int end,int max,bool addpath) {
        int n=0;
        while(pos<end){
            if(addpath)pos+=4;
            if(pos>=end || b[pos]>max)throw new InvalidDataException();
            pos+=1+(b[pos]+7)/8;
            n++;
        }
        if(pos!=end)throw new InvalidDataException();
        return n;
    }
    public static void Run(string file,string dst) {
        if(File.Exists(dst)) return;
        var c=new Dictionary<string,long>();var pad=new byte[12];
        var b=new byte[1<<20];long ord=0;
        using(var raw=File.OpenRead(file))
        using(var gz=new GZipStream(raw,CompressionMode.Decompress))
        using(var s=new BufferedStream(gz,1<<20))
        using(var w=new BinaryWriter(new BufferedStream(File.Create(dst+".partial"),1<<20))){
            while(true){
                int lead=s.ReadByte();if(lead<0)break;
                b[0]=(byte)lead;s.ReadExactly(b,1,11);ord++;
                long time=(long)U4(b,0)*1000000;
                int typ=U2(b,4),sub=U2(b,6),len=(int)U4(b,8);
                if(len<0||len>b.Length)throw new InvalidDataException("MRT size");
                s.ReadExactly(b,0,len);
                if(typ!=16&&typ!=17){Inc(c,"other_type");continue;}
                if(sub==0||sub==5){Inc(c,"state_change");continue;}
                if(sub!=1&&sub!=4&&sub!=8&&sub!=9){Inc(c,"other_subtype");continue;}
                int i=typ==17?4:0;
                if(i==4)time+=U4(b,0);
                int width=(sub==4||sub==9)?4:2;
                uint peer=width==4?U4(b,i):(uint)U2(b,i);
                i+=2*width+2;
                int ip=U2(b,i);i+=2;
                if(ip!=1&&ip!=2){Inc(c,"unsupported_afi");continue;}
                int addr=i;
                i+=ip==1?8:32;
                if(i+19>len||U2(b,i+16)!=len-i){Inc(c,"bad_frame");continue;}
                if(b[i+18]!=2){Inc(c,"non_update");continue;}
                i+=19;
                int ann=0,wd=0,path=0,plen=0;
                bool addpath=sub==8||sub==9;
                try{
                    if(i+4>len)throw new InvalidDataException();
                    int wl=U2(b,i);i+=2;
                    if(i+wl+2>len)throw new InvalidDataException();
                    wd=Count(b,i,i+wl,32,addpath);i+=wl;
                    int end=i+2+U2(b,i);i+=2;
                    if(end>len)throw new InvalidDataException();
                    while(i<end){
                        if(i+3>end)throw new InvalidDataException();
                        bool ext=(b[i]&16)!=0;int kind=b[i+1];
                        int size=ext?U2(b,i+2):b[i+2];i+=ext?4:3;
                        if(i+size>end)throw new InvalidDataException();
                        if(kind==2){
                            path=i;plen=size;int j=i;
                            while(j<i+size){
                                if(j+2>i+size)throw new InvalidDataException();
                                j+=2+width*b[j+1];
                            }
                            if(j!=i+size)throw new InvalidDataException();
                        }
                        if(kind==14||kind==15){
                            int af=U2(b,i);
                            if(size<3||(af!=1&&af!=2)||b[i+2]!=1)throw new InvalidDataException();
                            if(kind==14)ann+=Count(b,i+5+b[i+3],i+size,af==1?32:128,addpath);
                            else wd+=Count(b,i+3,i+size,af==1?32:128,addpath);
                        }
                        i+=size;
                    }
                    ann+=Count(b,end,len,32,addpath);
                }catch(InvalidDataException){Inc(c,"bad_or_unsupported_update");continue;}
                if(ann+wd==0){Inc(c,"empty");continue;}
                w.Write(time);w.Write(ord);w.Write(peer);w.Write((byte)ip);
                if(ip==1)w.Write(pad);w.Write(b,addr,ip==1?4:16);
                w.Write(ann);w.Write(wd);w.Write((byte)width);
                // Reversible, ordered AS segment bytes kept separately from endpoints.
                w.Write((ushort)plen);w.Write(b,path,plen);
                Inc(c,"updates");if(typ==17)Inc(c,"microsecond");
            }
        }
        c["raw"]=ord;
        File.WriteAllText(dst+".json",JsonSerializer.Serialize(c));
        File.Move(dst+".partial",dst);
    }
}
