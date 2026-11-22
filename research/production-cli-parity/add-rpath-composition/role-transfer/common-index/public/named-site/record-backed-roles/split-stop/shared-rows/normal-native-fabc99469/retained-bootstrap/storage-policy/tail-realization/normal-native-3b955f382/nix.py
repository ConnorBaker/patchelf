from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0));g=next(r.glob('research/**/retained-bootstrap/root-review/ordinary.py'));src=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1');bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
code=g.read_text();assert code.count('lean,"--run",main,')==1;code=code.replace('lean,"--run",main,','lean,')
sys.path.insert(0,str(g.parent));ns={'__name__':'measured','__file__':str(g)};exec(compile(code,str(g),'exec'),ns);res={}
for name,e in [('previous',d/'previous'),('upstream',kit.REFERENCE),('candidate',ed)]:
 res[name]=ns['trial'](e,d,None,src,bash)
put('nix.json.gz',res)
