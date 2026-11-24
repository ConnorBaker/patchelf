"""Differentiate literal operand bytes, @file expansion, and the raw original name."""
from pathlib import Path
import hashlib,json,shutil,subprocess as sp,sys
def run(exe,path,*args):
    r=sp.run([exe,*args,path],capture_output=True)
    return [r.returncode,r.stdout.hex(),r.stderr.hex()]
def check(w):
    sys.path.insert(0,str(w/'fixtures'));sys.path.insert(0,str(w/'editor/tests'))
    import packages
    from comparison import sections
    from named_paths import independent_pool
    d=w/'fixtures'/'dynamic';src=d/'original.so';pool=packages.decode(src)[0]
    prior=pool.replace(b'client.so',b'\xffhared.so');raw=independent_pool(src.read_bytes(),prior,sections)
    (d/"raw-original.so").write_bytes(raw)
    arg=w/'operand';arg.write_bytes(b'libanswer.so')
    dst=d/'argv.so';exe=w/'editor/.lake/build/bin/patchelf'
    release={}
    for label,value in [('literal','libanswer.so'),('from-file','@'+str(arg))]:
        dst.write_bytes(raw)
        res=run(exe,dst,'--print-soname','--set-soname',value)
        reread=run(exe,dst,'--print-soname')
        assert res==[0,b'\xffhared.so\n'.hex(),''] and reread==[0,b'libanswer.so\n'.hex(),'']
        release[label]={'before-stdout':res,'fresh-stdout':reread,'published':hashlib.sha256(dst.read_bytes()).hexdigest()}
    assert release['literal']==release['from-file']
    (w/'argv.json').write_text(json.dumps(release,indent=2)+'\n')
if __name__=='__main__':check(Path.cwd())
