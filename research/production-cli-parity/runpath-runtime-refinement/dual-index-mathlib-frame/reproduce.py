#!/usr/bin/env python3
"""Fresh actual production slice; same caller and controls, two frame proofs."""
import argparse,hashlib,json,os,pathlib,subprocess,time,tarfile,sys
ap=argparse.ArgumentParser();ap.add_argument('--production-repo',type=pathlib.Path);ap.add_argument('--mathlib',required=True,type=pathlib.Path);ap.add_argument('--lake',required=True,type=pathlib.Path);ap.add_argument('--out',required=True,type=pathlib.Path);a=ap.parse_args()
q=pathlib.Path(__file__).resolve().parent;r=json.loads((q/'receipt.json').read_text());out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()):raise SystemExit('output directory must be empty')
math=a.mathlib.resolve();lake=a.lake.resolve();repo=a.production_repo.resolve() if a.production_repo else None
assert subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD'],text=True).strip()==r['mathlib_commit']
assert hashlib.sha256((math/'Mathlib/Data/Set/Piecewise.lean').read_bytes()).hexdigest()==r['piecewise_sha256']
records=[]
def run(name,args,imports):
 t=time.monotonic();p=subprocess.run([str(lake),'env','lean',*args],cwd=math,env=dict(os.environ,LEAN_PATH=str(imports)),capture_output=True,text=True)
 (out/(name+'.log')).write_text(p.stdout+p.stderr);records.append(dict(name=name,exit=p.returncode,seconds=time.monotonic()-t));(out/'report.json').write_text(json.dumps(records,indent=2)+'\n')
 if p.returncode:raise SystemExit(name+' failed; inspect its log')
src=out/'source';base=out/'std';variant=out/'mathlib';vsrc=out/'variant-source'
for row in r['sources']:
 with tarfile.open(q/'production-slice.tar.xz','r:xz') as archive:b=archive.extractfile(row['path']).read()
 if repo:assert subprocess.check_output(['git','-C',str(repo),'show',r['production_commit']+':'+row['path']])==b
 assert hashlib.sha256(b).hexdigest()==row['sha256']
 dest=src/(row['module'].replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
p=src/'Patchelf/Elf/StoredNeeded.lean';s=p.read_text();needle='getElem?_pos src (s.pos+i) inside,Option.some.injEq]';assert s.count(needle)==1;p.write_text(s.replace(needle,needle[:-1]+',Option.getD_some]'))
for row in r['sources']:
 rel=row['module'].replace('.','/');dest=base/(rel+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 run('std-build-'+row['module'],(['-DwarningAsError=true'] if row['module'].split('.')[-1] in ['StoredNeeded','PathIndexAssignments'] else [])+['-DmaxHeartbeats=200000','-R',str(src),'-o',str(dest),str(src/(rel+'.lean'))],base)
for f in base.rglob('*'):
 if f.is_file() and not f.name.startswith(('StoredNeeded.','PathIndexAssignments.')):
  target=variant/f.relative_to(base);target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(f)
p=vsrc/'Patchelf/Elf/StoredNeeded.lean';p.parent.mkdir(parents=True,exist_ok=True);s=(src/'Patchelf/Elf/StoredNeeded.lean').read_text();start=s.index('theorem emit_read ');end=s.index('\ndef scalar ',start);s=s[:start]+(q/'FrameProof.lean.txt').read_text()+s[end:];s=s.replace('public import Patchelf.Elf.ClassCacheNotes','public import Patchelf.Elf.ClassCacheNotes\npublic import Mathlib.Data.Set.Piecewise');p.write_text(s)
for name,root in [('StoredNeeded',vsrc),('PathIndexAssignments',src)]:
 run('mathlib-build-'+name,['-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(root),'-o',str(variant/f'Patchelf/Elf/{name}.olean'),str(root/f'Patchelf/Elf/{name}.lean')],variant)
for mode,imports in [('std',base),('mathlib',variant)]:
 run(mode+'-caller',['-DwarningAsError=true','-DmaxHeartbeats=200000',str(q/'ActualCaller.lean')],imports)
 for name in ['Controls32','Overlap']:run(mode+'-'+name,['--run',str(q/(name+'.lean'))],imports)
 run(mode+'-imports',[str(q/'Imports.lean')],imports)
for name in ['Controls32','Overlap']:assert (out/('std-'+name+'.log')).read_bytes()==(out/('mathlib-'+name+'.log')).read_bytes()
print('PASS: fresh 9-source Std slice, 2-source Mathlib reverse, identical caller and 31 actual controls per branch')

subprocess.run([sys.executable,str(q/'measure-imports.py'),'--mathlib',str(math),'--sdk',str(lake.parent.parent),'--std-imports',str(out/'std-imports.log'),'--mathlib-imports',str(out/'mathlib-imports.log'),'--out',str(out/'import-cost.json')],check=True)
