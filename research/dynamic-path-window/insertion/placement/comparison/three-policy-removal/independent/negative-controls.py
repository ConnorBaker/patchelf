from pathlib import Path
import os,json,subprocess,hashlib
w=Path(__file__).resolve().parent;p=w/'repo/research/dynamic-path-window/insertion/placement/comparison';out=w/'extra-controls';out.mkdir(exist_ok=False)
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','LANG','LC_ALL','ELAN_HOME','TMPDIR']};env['LEAN_PATH']=str(w/'imports');lake='/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin/lake';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();rows=[]
def call(label,source,*args):
 r=subprocess.run([lake,'env','lean','--run',str(source),*map(str,args)],cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True,timeout=180)
 (out/(label+'.stdout')).write_text(r.stdout);(out/(label+'.stderr')).write_text(r.stderr)
 return r
for name,text in [('capacity-only.elf','shared'),('symbol-overlap.elf','$ORIGIN/lib')]:
 src=w/'replay'/name;before=sha(src);mid=out/(name+'.middle');dst=out/(name+'.none');mid.write_bytes(b'keep')
 r=call(name,p/'three-policy-removal/sources/RunThenRemoveMain.lean',src,text,mid,dst)
 assert r.returncode!=0 and mid.read_bytes()==b'keep' and not dst.exists() and sha(src)==before
 rows.append({'source':before,'request':text,'public_normal_run':'refused','exit':r.returncode,'error':r.stderr.strip(),'sentinel_unchanged':True})
src=w/'replay/symbol-overlap.elf';dst=out/'raw-fresh.elf'
cli=p/'single-source-newtext/sources/SingleSourceMain.lean';assert sha(cli)==sha(w/'catalogue-sources/SingleSourceMain.lean')
r=call('raw-fresh',cli,src,dst,'$ORIGIN/lib');assert r.returncode==0
reader=p/'runtime-symbol-runpath-choice/SymbolRunpathMain.lean'
old=call('old-observation',reader,'read',src);new=call('raw-new-observation',reader,'read',dst);assert old.returncode==new.returncode==0
import ast
parse=lambda s:ast.literal_eval(s.replace('true','True').replace('false','False'))
a,b=parse(old.stdout),parse(new.stdout);assert a[2][3]==(True,[]) and b[2][3]==(True,list(b'$ORIGIN/lib'))
rows.append({'source':sha(src),'raw_output':sha(dst),'request':'$ORIGIN/lib','raw_low_fresh':'accepted','old_symbol3':a[2][3],'new_symbol3':b[2][3],'conclusion':'Strong union refuses a real raw-writer success that changes the registered symbol-name observation. This does not establish impossibility for other placements.'})
(out/'report.json').write_text(json.dumps(rows,indent=2)+'\n');print(json.dumps(rows,indent=2))
