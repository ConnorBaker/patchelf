"""Exercise the precise bare in-place argv and write selected by the file theorem."""
from pathlib import Path
import os,runpy,shutil,subprocess
model=runpy.run_path(str(Path(__file__).resolve().parent.parent/'independent.py'))

def compare(w,exe):
    for kind,src in model['prepare'](w):
        f=w/'caller.so'; shutil.copy2(src,f); os.utime(f,ns=(10**9,10**9))
        old_writes=model['inspect'](src)
        result=subprocess.run([exe,'--replace-needed',model['original_name'],model['requested'],f],capture_output=True)
        assert (result.returncode,result.stdout,result.stderr)==(0,b'',b'')
        assert f.stat().st_mtime_ns!=10**9 and model['probe'](f).stdout=='79 107\n'
        expect=w/'from-output.so'
        subprocess.run([exe,'--replace-needed',model['original_name'],model['requested'],'--output',expect,src],check=True)
        assert expect.read_bytes()==f.read_bytes()
        indices,names,pool,off=model['inspect'](f)
        assert (pool,off)==old_writes[2:] and names[1:]==(b'otherABI.so',)*2 and indices[1]==indices[2]
        print(kind,'in-place mtime changed; bytes = explicit output; quiet; provider=79 marker=107')
