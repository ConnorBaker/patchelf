import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for n in ('out','cli','proof','lib','lean','seeds','layout','original','gates','roleimports','rolestage'):
 p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();a.out.mkdir(exist_ok=False)
h=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
lib=os.pathsep.join([str(a.proof),str(a.lib),str(a.lib.parents[3]/'.lake/packages/Cli/.lake/build/lib/lean')])
def call(args,env=None):
 z=subprocess.run(args,capture_output=True,env=env,timeout=55)
 return {'status':z.returncode,'stdout':z.stdout.decode(errors='replace').strip(),'stderr':z.stderr.decode(errors='replace').strip()}
cases={'baseline':a.original,'overlap':a.layout,'reloc-shared':a.seeds/'relocation-final/source0','reloc-separated':a.seeds/'relocation-final/source16','duplicate-interp':a.seeds/'flag-packet/duplicate-interp','empty-load':a.seeds/'flag-packet/empty-incongruent-load', 'growth-15':a.seeds/'growth-15','growth-16':a.seeds/'growth-16'}
for key,input in cases.items():
 d=a.out/key;d.mkdir();src=d/'original';shutil.copyfile(input,src);src.chmod(0o755)
 dest=d/'destination';dest.write_bytes(b'untouched-destination')
 rec={'source':h(src),'before':h(dest)}
 env=dict(os.environ,LEAN_PATH=lib)
 rec['sourceWitness']=call([a.lean,'--run',a.proof/'OriginalWitness.lean',src,'libc.so.6'],env)
 roleenv=dict(os.environ,LEAN_PATH=os.pathsep.join([str(a.rolestage),str(a.roleimports),str(a.lib)]))
 rec['recordWitness']=call([a.lean,'--run',a.rolestage/'RoleWitness.lean',src,'libc.so.6'],roleenv)
 rec['gate']=call([a.lean,'--run',a.gates,src],env)
 if key.startswith('growth-'):
  rec['capacity']=call([a.lean,'--run',Path(__file__).with_name('SectionCapacity.lean'),src],env)
  assert rec['capacity']['status']==0 and rec['capacity']['stdout'].endswith('true' if key=='growth-16' else 'false')
 rec['normal']=call([a.cli,'--set-rpath','libc.so.6','--output',dest,src])
 rec['after']=h(dest);rec['kernelOriginal']=call([src,'--version'])
 if rec['normal']['status']==0:
  dest.chmod(0o755);rec['kernelTarget']=call([dest,'--version'])
 assert rec['sourceWitness']['status']==rec['gate']['status']==0,(key,rec)
 assert (rec['recordWitness']['status']==0)==(key!='reloc-shared')
 assert (rec['normal']['status']==0)==(key in ('baseline','reloc-separated','growth-16'))
 assert h(src)==h(input)
 if rec['normal']['status']!=0:assert rec['after']==rec['before']
 (d/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(key,rec['normal']['status'],rec['gate']['stdout'],flush=True)
