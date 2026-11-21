"""One auto-clean selected lower source-reverse; no native build or guest."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--sdk-bin',type=Path,required=True);ap.add_argument('--base',type=Path);ap.add_argument('--selected',type=Path);a=ap.parse_args();repo=a.repo.resolve();sdk=a.sdk_bin.resolve();here=Path(__file__).resolve().parent
if not(a.base or a.selected):ap.error('provide --base exact678 or --selected verified9c1 tier')
H=lambda b:hashlib.sha256(b).hexdigest()
g=lambda r,p:subprocess.check_output(['git','-C',repo,'show',r+':'+p])
q='research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/field-image/'
def block(t,start,end):return t[t.index(start):t.index(end,t.index(start))]
old=g('67896975a','lean/Patchelf/Elf/ClassPathSlot.lean').decode();new=g('9c1ae41a','lean/Patchelf/Elf/ClassPathSlot.lean').decode()
assert block(old,'def setClassPath ','/-- Source election')==block(new,'def setClassPath ','/-- Source election')
assert block(old,'def mipsPathResidual ','def mipsPathObjects ')==block(new,'def mipsPathResidual ','def mipsPathObjects ')
c=[g(r,'lean/Patchelf/Elf/ClassCacheNotes.lean').decode()for r in ['67896975a','9c1ae41a']];assert 'theorem worlds_both' in (here/'source/SelectedObservers.lean').read_text()
comparison=(here/'source/SelectedObservers.lean').read_text()
def decl(text,start,end):
 t=block(text,start,end)
 if '/--' in t:t=t[:t.rfind('/--')]
 return t.strip()
assert decl(c[0],'def phtWorlds ','def checkedPages ').replace('def phtWorlds ','def priorWorlds ',1) in comparison
oldMips=g('67896975a','lean/Patchelf/Elf/MipsRuntime.lean').decode()
for name,text,end,alias in [('View.mipsRoles',oldMips,'def linuxMips32','priorroles'),('mipsPathObjects',old,'/-- Reopen','priorobjects'),('mipsPathVersions',old,'def setClassPath','priorversions')]:
 b=decl(text,'def '+name+' ',end).replace('def '+name+' ','def '+alias+' ',1).replace('phtWorlds','priorWorlds')
 assert b in comparison,(name,'old reference body differs')
with tempfile.TemporaryDirectory(prefix='mips-selected-outer-')as t:
 w=Path(t)
 if a.selected:
  lower=a.selected.resolve();meta=json.loads(gzip.decompress((here/'product-bindings.json.gz').read_bytes()))
  for n,row in meta['modules'].items():
   p=n.replace('.','/');assert H((lower/'src'/(p+'.lean')).read_bytes())==row['sourceSHA256'];assert H((lower/'lib'/(p+'.olean')).read_bytes())==row['artifactSHA256']
 else:
  shutil.copyfile(here/'build-selected.py',w/'build-selected.py');subprocess.run(['python3',w/'build-selected.py','--repo',repo,'--base',a.base.resolve(),'--sdk-bin',sdk],check=True);lower=w
 proof=w/'proof';proof.mkdir();shutil.copytree(here/'source',proof,dirs_exist_ok=True)
 early=g('95a5add9f',q+'public-growth/Early.lean');(proof/'Early.lean').write_bytes(early)
 env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(proof)+':'+str(lower/'lib'))
 for n in ['SelectedObservers','Early','SelectedDispatch','Transfer','Cases']:
  subprocess.run([sdk/'lean','--root',proof,'-DwarningAsError=true','-o',proof/(n+'.olean'),proof/(n+'.lean')],env=env,check=True)
 subprocess.run([sdk/'leanchecker','Transfer'],env=env,check=True)
 original=gzip.decompress(g('73ea49ca','research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz'));expected=json.loads(g('95a5add9f',q+'public-realization/results.json'))
 results={}
 for name in ['free','occupied']:
  f=w/(name+'.elf');f.write_bytes(original[:2008]+bytes([name=='occupied'])+original[2009:]);dest=w/name
  subprocess.run([sdk/'lean','--root',proof,'--run',proof/'Cases.lean',f,dest],env=env,check=True)
  results[name]={}
  for case in ['normal','X','Y']:
   data=(w/(name+'.'+case)).read_bytes();e=expected[name+'.elf']['outputs'][case];assert H(data)==e['sha256']and len(data)==e['bytes'];results[name][case]={'sha256':H(data),'bytes':len(data)}
 assert results==json.loads((here/'results.json').read_bytes())
 print('PASS: selected9c1 actual outer transfer/kernel; six exact95a package outputs; temporary tier retired')
