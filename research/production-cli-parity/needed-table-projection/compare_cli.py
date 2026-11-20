"""Relink one source-controlled NEEDED selector on a built Lean package, then compare real CLI invocations."""
import argparse,hashlib,json,shlex,statistics,subprocess
from pathlib import Path
import os
import shutil

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--project',required=True,type=Path)
p.add_argument('--lean',required=True,type=Path)
p.add_argument('--historical',required=True,type=Path,help='CheckTables.lean containing denseSelect')
p.add_argument('--result',required=True,type=Path)
p.add_argument('--input',required=True,type=Path)
p.add_argument('--binary',required=True,type=Path)
args=p.parse_args()
out=args.result.resolve();out.mkdir(parents=True,exist_ok=False);proj=args.project.resolve()
src=proj/'Patchelf/Elf/StoredNeeded.lean'
lib=proj/'.lake/build';ir=lib/'ir/Patchelf/Elf';name='StoredNeeded'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd,log,env=None):
 with (out/log).open('wb') as dest:subprocess.run(cmd,cwd=out,stderr=subprocess.STDOUT,stdout=dest,env=env,check=True)
def trace(path):
 s=json.loads(path.read_text())['log'][0]['message']
 assert s.startswith('.> ')
 return shlex.split(s[3:])
old=args.historical.read_text()
old=old[old.index('def denseSelect '):old.index('def sameSelection')].replace('def denseSelect ','def select ').strip()
s=src.read_text();assert s.count('def select ')==1
a=s.index('def select ');b=s.index('abbrev Value',a)
assert 'viewTables hdr size program sectionRow' in s[a:b]
( out/'Patchelf/Elf').mkdir(parents=True)
candidate=args.binary.resolve()
link=trace(lib/'bin/patchelf.trace')
# Freeze all package objects at the same point. Toolchain and system libraries remain SDK inputs.
archive=out/'link-inputs';archive.mkdir()
bindings={}
for i,x in enumerate(link):
 if x.endswith(('.o.export','.a')) and Path(x).is_file():
  snap=archive/(str(i)+'-'+Path(x).name);shutil.copy2(x,snap)
  bindings[Path(x).as_posix()]=digest(snap)
  if not x.endswith('/'+name+'.c.o.export'):link[i]=str(snap)
variants={}
for label,text in [('dense',s[:a]+old+'\n\n'+s[b:]),('projected',s)]:
 mod=out/'Patchelf/Elf/StoredNeeded.lean';mod.write_text(text)
 folder=out/label;folder.mkdir()
 c=folder/(name+'.c');o=folder/(name+'.c.o.export');exe=out/(label+'-patchelf')
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[lib/'lib/lean',proj/'.lake/packages/Cli/.lake/build/lib/lean'])))
 run([args.lean.resolve(),'-DwarningAsError=true','-DmaxHeartbeats=200000','-c',c,'--setup',ir/(name+'.setup.json'),'Patchelf/Elf/StoredNeeded.lean'],label+'-lean.log',env)
 cmd=trace(ir/(name+'.c.o.export.trace'))
 cmd=[str(o) if x.endswith('/'+name+'.c.o.export') else str(c) if x.endswith('/'+name+'.c') else x for x in cmd]
 run(cmd,label+'-cc.log')
 cmd=link.copy();cmd[cmd.index('-o')+1]=str(exe)
 assert sum(x.endswith('/'+name+'.c.o.export') for x in cmd)==1
 cmd=[str(o) if x.endswith('/'+name+'.c.o.export') else x for x in cmd]
 run(cmd,label+'-link.log')
 variants[label]=dict(source=digest(mod),c=digest(c),obj=digest(o),exe=digest(exe))
assert variants['projected']['exe']==digest(candidate), 'projected relink differs from frozen executable'
inputfile=args.input.resolve();initial=digest(inputfile)
request=['--replace-needed','libm.so.6','libz.so.1','--replace-needed','libz.so.1','libm.so.6']
rows=[]
for i,label in enumerate(['authority','dense','projected','authority','dense','projected','dense','projected']):
 exe=candidate if label=='authority' else out/(label+'-patchelf'); dest=out/f'out-{i}'
 stats=out/f'time-{i}';run(['/usr/bin/time','-f','%M %U %S %e','-o',stats,exe,*request,'--output',dest,inputfile],f'run-{i}.log')
 rss,u,s,wall=stats.read_text().split()
 rows.append(dict(variant=label,peak_rss_kib=int(rss),user_sec=float(u),sys_sec=float(s),wall_sec=float(wall),sha256=digest(dest)))
assert len({r['sha256'] for r in rows})==1 and rows[0]['sha256']!=initial and initial==digest(inputfile)
run(['readelf','-dW',inputfile],'before.stdout')
run(['readelf','-dW',out/'out-0'],'after.stdout')
needed=lambda f:[line.split('Shared library: [')[1].split(']')[0] for line in (out/f).read_text().splitlines() if '(NEEDED)' in line]
before,after=needed('before.stdout'),needed('after.stdout')
m={'libm.so.6':'libz.so.1','libz.so.1':'libm.so.6'}
assert after==[m.get(x,x) for x in before] and set(m)<=set(before)
result=dict(input=str(inputfile),source_sha256=initial,argv=request,authority=digest(candidate),variants=variants,link_input_sha256=bindings,rows=rows,source_needed=before,target_needed=after,unchanged_input=True)
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
