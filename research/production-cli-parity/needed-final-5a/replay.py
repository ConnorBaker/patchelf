#!/usr/bin/env python3
"""Fresh bounded proof replay against the already built, independently consistent 5a parent."""
import argparse,gzip,hashlib,json,os,subprocess,tarfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['product','sdk','fixtures','providers','qemu','sysroot','editor','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent;a.out.mkdir();stage=a.out/'proof';stage.mkdir()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
ledger=json.loads((here/'whole-ledger.json').read_text());names=json.loads((here/'order.json').read_text());lib=a.product/'.lake/build/lib/lean'
assert sha(a.editor)==ledger['native_sha256'],'wrong executable'
for n,v in ledger['sources'].items():
 if v['kind']=='production':
  rel=n.replace('.','/');assert sha(a.product/(rel+'.lean'))==v['sha256'],n
  assert sha(lib/(rel+'.olean'))==v['artifact_sha256'],n
for rel,digest in json.loads((here/'parent-facets.json').read_text()).items():assert sha(lib/rel)==digest,rel
with tarfile.open(here/'sources.tar.gz')as t:t.extractall(stage,filter='data')
(stage/'Patchelf/Elf').mkdir(parents=True,exist_ok=True)
for f in (lib/'Patchelf').rglob('*'):
 if f.is_file():
  target=stage/'Patchelf'/f.relative_to(lib/'Patchelf');target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(f.resolve())
# Never overwrite inherited artifacts: unlink only selected research names before fresh compilation.
for n in names:
 for suffix in ['.olean','.ir','.olean.private','.olean.server']:
  f=stage/(n.replace('.','/')+suffix)
  if f.is_symlink():f.unlink()
env={'PATH':str(a.sdk.resolve())+':/usr/bin:/bin','LC_ALL':'C','LEAN_PATH':os.pathsep.join(map(str,[stage.resolve(),lib.resolve(),(a.product/'.lake/packages/Cli/.lake/build/lib/lean').resolve()]))}
logs={}
def run(label,args):
 r=subprocess.run(list(map(str,args)),cwd=stage,env=env,capture_output=True,text=True);(a.out/(label+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(label,r.returncode);logs[label]=r.stdout;return r.stdout
bindings=[]
for n in names:
 rel=n.replace('.','/');source=stage/(rel+'.lean');assert sha(source)==ledger['sources'][n]['sha256'],n
 deps=run('deps-'+n,[a.sdk/'lean','--deps',source]);before={}
 for line in deps.splitlines():
  f=Path(line)
  if f.suffix=='.olean':
   for suffix in ['.olean','.ir','.olean.private','.olean.server']:
    q=f.with_suffix(suffix)
    if q.exists():before[str(q)]=sha(q)
 run('compile-'+n,[a.sdk/'lean','-j1','-DwarningAsError=true','-o',stage/(rel+'.olean'),source])
 assert all(sha(Path(q))==v for q,v in before.items()),n
 bindings.append({'module':n,'source':sha(source),'artifact':sha(stage/(rel+'.olean')),'inputs':before})
(stage/'AuditFinal.lean').write_bytes((here/'AuditFinal.lean').read_bytes());run('audit',[a.sdk/'lean','-j1','-DwarningAsError=true',stage/'AuditFinal.lean'])
for n in ['Public136','PublicObjects']:run('kernel-'+n,[a.sdk/'leanchecker',n])
base=json.loads((here/'baseline.json').read_text());files=[str((a.fixtures/n).resolve())for n in sorted(base['swapNative'])]
(stage/'CheckSwaps.lean').write_text('import SwapCase\n#eval inspectSwap '+json.dumps(files)+'\n')
values=run('literal-six',[a.sdk/'lean','-j1','-DwarningAsError=true',stage/'CheckSwaps.lean'])
assert sorted(x.split('/')[-1]for x in values.splitlines())==sorted(base['swapCertificates'])
run('commands',['/usr/bin/python3',here/'commands.py','--editor',a.editor,'--fixtures',a.fixtures,'--providers',a.providers,'--qemu',a.qemu,'--sysroot',a.sysroot,'--baseline',here/'baseline.json','--out',a.out/'commands'])
(a.out/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(bindings,sort_keys=True).encode(),mtime=0));(a.out/'report.json').write_text(json.dumps({'pass':True,'research_modules':len(names),'literal_source_qualifiers':6,'public_commands':6,'binding_mismatches':0},indent=2)+'\n');print('PASS: 61 fresh proof modules, source qualifiers, kernels and six actual commands')
