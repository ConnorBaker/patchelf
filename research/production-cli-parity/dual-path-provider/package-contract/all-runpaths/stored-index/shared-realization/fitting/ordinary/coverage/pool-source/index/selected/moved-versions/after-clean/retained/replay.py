"""Check the selected product/cleanup inputs, rebuild the proof, and run the original families."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('sdk_bin',type=Path)
p.add_argument('original',type=Path)
p.add_argument('prefix',type=Path,nargs='+',help='verified 74a moved-cleanup and its product imports')
args=p.parse_args()
sdk=args.sdk_bin.resolve()
base=[d.resolve() for d in args.prefix]
g=json.load(gzip.open(here/'bindings.json.gz'))
new={'CleanInput','ImportFrame','LiftImports','FinalVersions74'}
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def locate(roots,n,ext):
    return next(d/(n.replace('.','/')+ext) for d in roots if (d/(n.replace('.','/')+ext)).is_file())
for n,rec in g.items():
    if n not in new:
        for ext,h in {'.lean':rec['sourceSHA'],**rec['facets']}.items():
            assert sha(locate(base,n,ext))==h,(n,ext)
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    roots=[d,*base]
    env=os.environ|dict(PATH=f'{sdk}:{os.environ["PATH"]}',LEAN_PATH=':'.join(map(str,roots)))
    repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
    original_frame='research/production-cli-parity/runtime-path-stop/version-symbol-association/relocation-bindings/ImportFrame.lean'
    (d/'ImportFrame.lean').write_bytes(subprocess.check_output(['git','-C',repo,'show','ad46347ea33c29b6b272838cc70b63b11110876a:'+original_frame]))
    subprocess.run(['patch','--quiet','ImportFrame.lean',here/'ImportFrame.patch'],cwd=d,check=True)
    shutil.copyfile(here.parents[2]/'clean-retention/CleanInput.lean',d/'CleanInput.lean')
    for n in ['LiftImports','FinalVersions74','RetainedCases']:
        shutil.copyfile(here/(n+'.lean'),d/(n+'.lean'))
    for n in ['CleanInput','ImportFrame','LiftImports','FinalVersions74','RetainedCases']:
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=d,env=env,check=True)
        if n in new:
            assert sha(d/(n+'.lean'))==g[n]['sourceSHA'] and sha(d/(n+'.olean'))==g[n]['facets']['.olean'],n
    subprocess.run([sdk/'leanchecker','FinalVersions74'],cwd=d,env=env,check=True)
    src=args.original.resolve()
    subprocess.run(['python3',here.parent/'inputs.py',src,d/'cases'],check=True)
    for n,target in [('installed',src),('word',d/'cases/word'),('slack',d/'cases/slack'),('missing',d/'cases/missing')]:
        expected='no' if n in ('word','slack') else 'yes'
        out=subprocess.check_output([sdk/'lean','--run','RetainedCases.lean',target,expected],cwd=d,env=env,text=True).strip()
        print(n,out,flush=True)
