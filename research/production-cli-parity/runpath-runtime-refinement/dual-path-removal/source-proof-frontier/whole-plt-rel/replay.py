#!/usr/bin/env python3
"""Replay against an explicitly built immutable source cut; does not cold-build it."""
import argparse,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('--lake',required=True);p.add_argument('--lean-root',required=True);p.add_argument('--rows',required=True);p.add_argument('--distinct',required=True);p.add_argument('--out',required=True);p.add_argument('--qemu');p.add_argument('--sysroot');a=p.parse_args()
h=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
here=pathlib.Path(__file__).resolve().parent;root=pathlib.Path(a.lean_root).resolve();out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=False)
record=json.loads((here/'report.json').read_text());results=[]
for f in record['files']:
 assert h(root/pathlib.Path(f['source']).relative_to('lean'))==f['sha256'],f['source']
def lean(*args):
 r=subprocess.run([a.lake,'env','lean','-DwarningAsError=true',*map(str,args)],cwd=root,capture_output=True,text=True,timeout=60)
 assert r.returncode==0,(args,r.stdout,r.stderr)
 return r.stdout
for n in ['Audit.lean','RelocationReaderCompatibility.lean','RuntimeRemovalWholeWitness.lean']:lean(here/n)
for c in record['cases']:
 name=c['case'];src=pathlib.Path(a.distinct if name=='distinct' else str(pathlib.Path(a.rows)/name)).resolve();dst=out/(name+'.elf');again=out/(name+'.again.elf')
 assert h(src)==c['input_sha256'],name
 stdout=lean('--run',here/'RuntimeRemovalWholeWitness.lean',src,dst)
 assert h(src)==c['input_sha256'] and h(dst)==c['output_sha256'],name
 lean('--run',here/'RuntimeRemovalWholeWitness.lean',dst,again);assert h(again)==h(dst)
 for flag in ['-sW','-rW']:
  assert subprocess.check_output(['readelf',flag,str(src)])==subprocess.check_output(['readelf',flag,str(dst)]),(name,flag)
 guests=[]
 if a.qemu and name!='distinct':
  assert a.sysroot,'--sysroot required with --qemu';dst.chmod(0o755)
  for provider,expected in [('none',127),('a',35),('b',88)]:
   env={'PATH':'/usr/bin:/bin','LC_ALL':'C'}
   if provider!='none':env['LD_LIBRARY_PATH']=str(pathlib.Path(a.rows).resolve()/provider)
   r=subprocess.run([a.qemu,'-L',a.sysroot,str(dst)],cwd=out,env=env,capture_output=True,timeout=10);assert r.returncode==expected,(name,provider,r.returncode)
   guests.append({'provider':provider,'exit':r.returncode})
 results.append({'case':name,'output_sha256':h(dst),'stdout':stdout,'guest':guests})
(out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print('Five source-useful removals and five repeated-absence identities PASS')
