"""Exercise per-role admission, sentinel preservation, and bytes on actual file publication."""
import json, os, subprocess as sp, sys, tempfile
from pathlib import Path
sdk,old,new,lower,fixtures=map(Path,sys.argv[1:])
sys.dont_write_bytecode=True
sys.path.insert(0,str(fixtures))
from fixture import generate

with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp);tag,_=generate(d)
    src=d/'split'; intended=bytearray(src.read_bytes());intended[tag]=15
    (d/'already').write_bytes(intended)
    cases=[]
    for kind,wanted in [('split','$ORIGIN'),('already','$ORIGIN'),('split','absent-name')]:
        for folder,mod in [(old,'TagApply'),(new,'TagFile'),(new,'StoredFile')]:
            out=d/'out';out.write_bytes(b'preexisting');out.chmod(0o751)
            p=sp.run([sdk/'lean','--run',folder/(mod+'.lean'),d/kind,wanted,out],
                     cwd=folder,capture_output=True,env=os.environ|{'LEAN_PATH':str(folder)+':'+str(lower)})
            expected=1 if wanted=='absent-name' or mod=='TagApply' else 0
            assert p.returncode==expected,(kind,mod,p.stderr)
            assert out.read_bytes()==(b'preexisting' if wanted=='absent-name' else intended)
            assert out.stat().st_mode&0o777==0o751
            if wanted=='$ORIGIN':
                code='import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())'
                assert sp.check_output([sys.executable,'-c',code,out],env={'LC_ALL':'C'}).strip()==b'37'
            cases.append([kind,mod,wanted,p.returncode,p.stderr.decode().strip(),
                          'unchanged sentinel' if wanted=='absent-name' else 'published'])
    print(json.dumps(cases,indent=2))
