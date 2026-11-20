"""Build and run the source-only contract against a pinned production import closure."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(__doc__)
for name in ('lean','imports','project','ordered','out'):
    parser.add_argument('--'+name, type=Path, required=True)
parser.add_argument('--authority',type=Path,help='verified production source/artifact catalogue for an explicit later binding')
parser.add_argument('--positive',nargs=2,action='append',default=[],metavar=('ELF','TEXT'))
parser.add_argument('--negative',nargs=2,action='append',default=[],metavar=('ELF','TEXT'))
parser.add_argument('--normal',type=Path,help='also compare emitted files to the pinned ordinary executable')
args = parser.parse_args()
here = Path(__file__).resolve().parent
out = args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
authority = json.loads((args.authority or here/'cone.json').read_text())['modules']
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
lib = args.imports.resolve()
for name, meta in authority.items():
    if name.startswith('Patchelf.'):
        path = Path(*name.split('.'))
        assert digest(args.project/(str(path)+'.lean')) == meta['source'], name
        assert digest(lib/(str(path)+'.olean')) == meta['olean'], name
env = dict(os.environ,LEAN_PATH=f'{out}{os.pathsep}{lib}')
lean = str(args.lean.resolve())
def call(command):
    return subprocess.run(list(map(str,command)),cwd=out,env=env,text=True,capture_output=True,timeout=180)
def checked(command):
    result = call(command)
    if result.returncode:
        raise RuntimeError((command,result.stdout,result.stderr))
    return result.stdout.strip()

locations = [(args.ordered,['FrozenFold','FrozenObservation','PreparedEffect']),
             (here.parent,['Restore','Compose','Sequence','SequenceMeaning']),
             (here.parent/'source-profile',['Intrinsic','Structural']),
             (here,['Origin','Trace','Choice','StockBound','TablePost','Tables','HeaderGeometry',
                    'OriginalMeaning','OriginalWitness','CurrentOperation'])]
records = {'sources':{},'cases':[]}
for directory,names in locations:
    for name in names:
        f = out/(name+'.lean')
        shutil.copyfile(directory/f.name,f)
        if name in authority:
            assert digest(f) == authority[name]['source'], name
        log = checked([lean,'-DwarningAsError=true','-o',name+'.olean',f.name])
        records['sources'][name] = {'source':digest(f),'compiler':log,'olean':digest(out/(name+'.olean'))}
for should_work, pairs in [(True,args.positive),(False,args.negative)]:
    for filename,text in pairs:
        src = Path(filename).resolve()
        original = digest(src)
        check = call([lean,'--run','OriginalWitness.lean',src,text])
        assert (check.returncode == 0) == should_work, (src,text,check)
        rec = {'source':original,'request':text,'witness':should_work}
        if should_work:
            case = out/str(len(records['cases']))
            case.mkdir()
            middle,end,again = [case/k for k in ['middle','removed','again']]
            checked([lean,'--run','CurrentOperation.lean','set',text,src,middle])
            checked([lean,'--run','CurrentOperation.lean','remove',middle,end])
            checked([lean,'--run','CurrentOperation.lean','remove',end,again])
            assert digest(again)==digest(end)
            if args.normal:
                normal = args.normal.resolve()
                checked([normal,'--set-rpath',text,'--output',case/'normal-middle',src])
                checked([normal,'--remove-rpath','--output',case/'normal-end',case/'normal-middle'])
                assert digest(case/'normal-middle')==digest(middle) and digest(case/'normal-end')==digest(end)
            rec.update(middle=digest(middle),removed=digest(end))
        assert digest(src)==original
        records['cases'].append(rec)
(out/'result.json').write_text(json.dumps(records,indent=2)+'\n')
