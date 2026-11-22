from pathlib import Path
import ctypes
import subprocess as sp, json, hashlib, os, sys
from concurrent.futures import ThreadPoolExecutor
def ordinary(tier,sdk,files,out):
    key="sdfjjsa4m5m5pddbg7qqd7zymszfpnm3"
    def test(case):
        n,mask,mode=case
        src=files/(n+".so"); dst=out/f"{n}-{mode}-{mask}";dst.write_bytes(b"sentinel")
        env={**os.environ,"LEAN_PATH":str(tier),"PATH":str(sdk)+":"+os.environ["PATH"]}
        h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
        before=h(src)
        cmd=[sdk/'lean','--run',tier/'Run.lean',mode,src,dst,'$ORIGIN/new',key,'482' if n in ('separated','overlap') else '456',str(mask)]
        p=sp.run(cmd,capture_output=True,text=True,env=env,cwd=tier)
        assert before==h(src)
        d=dst.read_bytes(); rows= "" if d==b"sentinel" else sp.run(['readelf','-dW',dst],check=True,capture_output=True,text=True).stdout
        warn=p.stderr.replace(str(src),'SOURCE').replace(str(dst),'DEST')
        symbol=sp.check_output(["nm","--defined-only","-D",src],text=True).split()[2]
        old_sym=getattr(ctypes.CDLL(str(src)),symbol)()
        new_sym=None if d==b"sentinel" else getattr(ctypes.CDLL(str(dst)),symbol)()
        assert old_sym==42 and new_sym in (None,42)
        return ('-'.join(map(str,case)),dict(source=before,rc=p.returncode,sha=h(dst),bytes=len(d),runpath='[$ORIGIN/new]' in rows,contains=key.encode() in d,source_symbol=old_sym,published_symbol=new_sym,stdout=p.stdout,stderr=warn))
    cases=[(n,mask,m) for n,mask in [('separated',191),('overlap',0),('all32',0),('last31',191)] for m in ('default','fallback')]+[('overlap',191,'fallback')]
    with ThreadPoolExecutor(3) as pool: return dict(pool.map(test,cases))
if __name__=='__main__':
    t,sdk,f,o=map(Path,sys.argv[1:])
    print(json.dumps(ordinary(t,sdk,f,o),indent=2,sort_keys=True))
