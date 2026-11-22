"""Compare the certified slot converter to each observation from the full selected public entry."""
import gzip, hashlib, json, os, runpy, subprocess, sys, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
stage,sdk=map(lambda p:Path(p).resolve(),sys.argv[1:])
matrix=json.load(gzip.open(here/'commands.json.gz'))
shared=runpy.run_path(str(here.parents[1]/'string-origins/upstream.py'))
normal=(here.parent/'Normal.lean').read_text()
assert normal.count('slot.val.convert 29')==normal.count('MappedPathSet.check src s raw false out')==1
direct=normal.replace('slot.val.convert 29','slot.val.convert (if mode == "force" then 15 else 29)').replace('MappedPathSet.check src s raw false out','MappedPathSet.check src s raw (mode == "force") out')
with tempfile.TemporaryDirectory(prefix='selected-direct-slot-') as temp:
    w=Path(temp);src=w/'inputs';src.mkdir();shared['make_inputs'](src);(w/'Direct.lean').write_text(direct)
    for original in sorted(src.iterdir()):
        for mode in ['run','force']:
            key=f'indexedSelected-{original.name}-{mode}';dest=w/key
            env=os.environ|{'LEAN_PATH':str(stage/'lib'),'PATH':str(sdk)+':'+os.environ['PATH']}
            p=subprocess.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','--run',w/'Direct.lean',mode,original,shared['REQUEST'].decode(),dest],env=env,cwd=w,capture_output=True,text=True)
            if original.name.endswith('separate'):
                assert p.returncode==0 and hashlib.sha256(dest.read_bytes()).hexdigest()==matrix[key]['sha256'],(key,p.stderr)
            else:
                assert p.returncode!=0 and not dest.exists() and 'versioned spelling shares changed bytes' in p.stderr,(key,p.stderr)
            print(key, 'same complete output' if p.returncode==0 else 'slot conflicts, later public output succeeds')
