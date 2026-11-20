"""Execute the four already published split DSOs in two AArch64 provider worlds."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
outputs,providers,alternate=map(lambda p:Path(p).resolve(),sys.argv[1:])
link=outputs/'providers'
if not link.exists():link.symlink_to(providers,target_is_directory=True)
assert link.resolve()==providers
expr='import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())'
results={}
for stem in ['source','split-order-source']:
    for mode in ['run','force']:
        target=outputs/f'{stem}-{mode}.so'
        obs=[]
        for search in ['',str(alternate)]:
            env=dict(os.environ,LD_LIBRARY_PATH=search)
            for name in ['LD_PRELOAD','LD_AUDIT']: env.pop(name,None)
            obs.append(subprocess.check_output([sys.executable,'-c',expr,target],env=env,text=True).strip())
        assert obs==['35 99','71 99' if mode=='run' else '35 99']
        results[target.name]=dict(sha256=hashlib.sha256(target.read_bytes()).hexdigest(),original=obs[0],alternate=obs[1])
print(json.dumps(results,indent=2))
