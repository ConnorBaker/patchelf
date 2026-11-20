import argparse, pathlib, hashlib, json, os, subprocess, re
p=argparse.ArgumentParser()
for n in ('lean','production','imports','output'): p.add_argument('--'+n,required=True)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent
lean=pathlib.Path(a.lean).resolve(); production=pathlib.Path(a.production).resolve(); parent=pathlib.Path(a.imports).resolve()
out=pathlib.Path(a.output).resolve(); out.mkdir(parents=True,exist_ok=False); imports=out/'imports'; imports.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
helper=production/'Patchelf/Elf/PathIndexAssignments.lean'
assert sha(helper)==sha(here/'PathIndexAssignments.frozen.lean'),'production helper source mismatch'
owned=('Patchelf/Elf/PathIndexAssignments.','PathIndexReadback.')
facets={str(f.relative_to(parent)):sha(f) for f in parent.rglob('*') if f.is_file() and ('.olean' in f.name or f.suffix=='.ir') and not any(str(f.relative_to(parent)).startswith(x) for x in owned)}
for rel in facets:
    target=imports/rel; target.parent.mkdir(parents=True,exist_ok=True); target.symlink_to(parent/rel)
env=os.environ.copy();env['LEAN_PATH']=str(imports); commands=[]
def run(source,root,flags,name):
    cmd=[str(lean),'-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(root),*flags,str(source)]
    r=subprocess.run(cmd,cwd=out,env=env,text=True,capture_output=True)
    (out/(name+'.log')).write_text(r.stdout+r.stderr)
    assert r.returncode==0,(name,r.stdout,r.stderr)
    commands.append({'source':source.name,'source_sha256':sha(source),'command':cmd,'exit':r.returncode})
run(helper,production,['-o',str(imports/'Patchelf/Elf/PathIndexAssignments.olean')],'helper')
run(here/'PathIndexReadback.lean',here,['-o',str(imports/'PathIndexReadback.olean')],'readback')
run(here/'Audit.lean',here,[],'audit')
for case in ('Controls32','Controls64'):run(here/(case+'.lean'),here,['--run'],case)
assert all(sha(parent/rel)==h for rel,h in facets.items()),'parent changed during replay'
log=(out/'audit.log').read_text();axioms={a.strip() for g in re.findall(r'depends on axioms: \[([^]]*)\]',log) for a in g.split(',')}
assert axioms<={'propext','Quot.sound','Classical.choice'},axioms
r={'status':'PASS','fresh_proof_modules':2,'fresh_audit':1,'owned_declarations':log.count('OWNED '),'axioms':sorted(axioms),'parent_artifacts_rehashed':len(facets),'parent_facets_sha256':hashlib.sha256(json.dumps(facets,sort_keys=True).encode()).hexdigest(),'controls':{c:(out/(c+'.log')).read_text().count(': true') for c in ('Controls32','Controls64')},'commands':commands}
(out/'report.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='commands'}))
