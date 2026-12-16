"""Revoke just this isolated doctl OAuth session after verified cloud teardown."""
from fleet import api,owned,keyid,prefix,link_names,private,doctl
import subprocess,urllib.parse,urllib.request,urllib.error
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs):return None
def main():
    assert not owned()
    assert not any(x['name'] in link_names for x in api('vpcs','peerings','list') or [])
    assert not any(x['id']==keyid for x in api('compute','ssh-key','list') or [])
    print('Verified zero remaining study VMs, links and remote key',flush=True)
    cfg=private/'do.yaml'
    cli=[doctl,'--config',str(cfg),'--context',prefix,'auth']
    token=subprocess.check_output(cli+['token'],text=True,stderr=subprocess.DEVNULL).strip()
    assert token.startswith('doo_v1_') and len(token.split())==1
    client=urllib.request.build_opener(NoRedirect())
    auth={'Authorization':'Bearer '+token}
    def test():
        try:
            req=urllib.request.Request('https://api.digitalocean.com/v2/droplets?per_page=1',headers=auth)
            with client.open(req,timeout=20) as r:return r.status
        except urllib.error.HTTPError as e:return e.code
    assert test()==200
    req=urllib.request.Request('https://cloud.digitalocean.com/v1/oauth/revoke',urllib.parse.urlencode({'token':token}).encode(),auth,method='POST')
    with client.open(req,timeout=20) as response:
        assert response.status in (200,204)
    if test()!=401:raise RuntimeError('Revocation not confirmed')
    print('OAuth access revoked, confirmed HTTP 401 with the previously valid token',flush=True)
    subprocess.run(cli+['remove'],capture_output=True,check=True,timeout=15)
    if cfg.exists():cfg.unlink()
    print('Temporary doctl sign-in removed',flush=True)
if __name__=='__main__':main()
