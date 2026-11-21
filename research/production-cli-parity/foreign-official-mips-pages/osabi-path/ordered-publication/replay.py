"""python3 replay.py PATH_TO_BOUND_391_LEAN_TREE SDK_BIN; no native build."""
import gzip,hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
base,sdk=map(lambda s:Path(s).resolve(),sys.argv[1:]);here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
path=here.parent;g=json.loads(gzip.decompress((path/'candidate/bindings.json.gz').read_bytes()))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def cmd(argv,env,cwd): return subprocess.check_output(argv,env=env,cwd=cwd,text=True)
for n,x in g.items():
 rel=Path(*n.split('.'));assert sha(base/rel.with_suffix('.lean'))==x['source'] and sha(base/rel.with_suffix('.olean'))==x['artifact'],n
flags=Path('Patchelf/CLI/Flags.lean');main=Path('Patchelf/Main.lean');old=(base/flags).read_text()
piece=lambda start,end: old[old.index('def '+start+' '):old.index('def '+end+' ')]
compare='import Patchelf.CLI.Flags\nnamespace Patchelf.CLI\nopen Patchelf.Elf\n'+piece('mipsModePublication','publishedMipsRoles').replace('def mipsModePublication','def referenceMode')+piece('mipsOsAbiPath','flagFile').replace('def mipsOsAbiPath','def referenceGrouped')+'theorem mode_identical : referenceMode = mipsModePublication := by rfl\ntheorem grouped_identical : referenceGrouped = mipsOsAbiPath := by rfl\nend Patchelf.CLI\n'
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp);data=w/'cases';original=gzip.decompress((path.parent/'mode-only/native-799efe3a/fixtures/free.elf.gz').read_bytes())
 factory=runpy.run_path(str(path.parent/'same-spelling-mode/replay.py'))
 split=w/'split';split.write_bytes(factory['prepare'](original,'split-order'))
 assert sha(split)=='0d0c4e710fb76faf69162806c5e87058295869c57c3d980d771eb6093b983f51'
 subprocess.run([sys.executable,here/'fixtures.py',split,data],check=True);(data/'free').write_bytes(original)
 for variant in ['original','generic','delayed']:
  v=w/variant;v.mkdir();src=v/'src';lib=v/'lib';src.mkdir();lib.mkdir()
  env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(lib),PROBE_INPUT=str(data))
  for n in g:
   rel=Path(*n.split('.'));a=base/rel.with_suffix('.olean')
   if variant!='original' and rel in [flags.with_suffix(''),main.with_suffix('')]:continue
   for f in a.parent.glob(a.stem+'.*'):
    if f.suffix in ('.olean','.private','.server','.ir'):
     dest=lib/f.relative_to(base);dest.parent.mkdir(exist_ok=True,parents=True);dest.symlink_to(f)
  if variant!='original':
   (v/'version').write_bytes(subprocess.check_output(['git','show','39196b7d:version'],cwd=repo))
   (src/flags).parent.mkdir(parents=True,exist_ok=True);(lib/flags).parent.mkdir(parents=True,exist_ok=True)
   (src/flags).write_text(old);shutil.copyfile(base/main,src/main)
   for patch in ['generic.patch']+(['delayed.patch'] if variant=='delayed' else []):
    subprocess.run(['patch','-s','-p1','-i',here/patch],cwd=src,check=True)
   for file in [flags,main]:
    cmd([sdk/'lean','-DwarningAsError=true','-o',lib/file.with_suffix('.olean'),file],env,src)
  (src/'Compare.lean').write_text(compare)
  cmd([sdk/'lean','-DwarningAsError=true','-o',lib/'Compare.olean','Compare.lean'],env,src)
  cmd([sdk/'leanchecker','Compare'],env,src)
  for mod,answer in [('Probe','ordered.txt'),('Nine','nine.txt')]:
   assert cmd([sdk/'lean','-DwarningAsError=true',here/(mod+'.lean')],env,src)==(here/answer).read_text()
  rows=json.loads((here/'normal.json').read_text())
  for x in rows:
   inp=data/('free' if x['case'] in ('change','combined') else 'interleaved');dest=v/'out';dest.write_bytes(b'unchanged')
   manifest=v/'argv';manifest.write_text('\t'.join(x['flags']+['--output',str(dest),str(inp)]))
   out=cmd([sdk/'lean',here/'Run.lean'],dict(env,PROBE_ARGV=str(manifest)),src)
   assert out.replace(str(inp),'INPUT')==x['stdout'] and sha(dest)==x['output'],x['case']
 print('Baseline and both compared products preserve exact ordered results, file actions and six literal commands.')
