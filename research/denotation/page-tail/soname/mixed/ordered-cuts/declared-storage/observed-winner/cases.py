"""Compare the public SET command, its reachable pair, and the stronger policy candidate."""
import hashlib,json,os,struct,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
def check(folder,sdk,working,native):
    sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    assert sha(native)=='301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8'
    src=folder/'width96';assert sha(src)=='fa316aa9c0bb2d9e1c188a10614a721ba65342e99f2a62ce99341d1ffc72ac45'
    src.chmod(0o755)
    original=sha(src);env=os.environ|{'LEAN_PATH':str(working)}
    found={}
    for name,word in [('short','x'),('long','$ORIGIN/../lib/long-directory-name')]:
        out=folder/('native-'+name);vm=folder/('vm-'+name);late=Path(str(vm)+'.later')
        r=subprocess.run([native,'--set-rpath',word,'--output',out,src],capture_output=True,text=True,check=True)
        assert not r.stdout and not r.stderr and sha(src)==original
        logs=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',HERE/'Cases.lean',src,word,vm],env=env,text=True)
        late.chmod(0o755)
        assert out.read_bytes()==vm.read_bytes()
        found[name]={'word':word,'roles':logs.splitlines(),'chosen':sha(out),'other':sha(late),'source':original,
            'exec':[subprocess.run([f],timeout=10).returncode for f in [src,out,late]],'outputBytes':[out.stat().st_size,late.stat().st_size]}
    b=bytearray((folder/'native-short').read_bytes());struct.pack_into('<QQ',b,0x198+16,0x6ffffffb,0x800)
    damaged=folder/'policy-candidate';damaged.write_bytes(b)
    assert subprocess.run([native,'validate',damaged],capture_output=True).returncode==0
    found['supplied']={'sha':sha(damaged),'probe':subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',HERE/'Policy.lean',src,damaged],text=True,env=env).strip()}
    return found
