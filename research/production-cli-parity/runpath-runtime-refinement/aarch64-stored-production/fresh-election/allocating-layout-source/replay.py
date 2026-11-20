#!/usr/bin/env python3
"""Warm, exact-artifact reproduction; no ELF execution or production build."""
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess,tempfile
p=argparse.ArgumentParser()
p.add_argument('--project',required=True,type=pathlib.Path,help='f233 lean/ directory')
p.add_argument('--lake',required=True,type=pathlib.Path)
p.add_argument('--input',required=True,type=pathlib.Path)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
r=json.loads((here/'receipt.json').read_text()); project=a.project.resolve()
assert sha(a.input)==r['input']['sha256'],'different input'
assert subprocess.check_output(['git','-C',str(project),'rev-parse','HEAD'],text=True).strip()==r['production_git']
for name,row in json.loads(gzip.decompress((here/'CLI-inputs.json.gz').read_bytes())).items():
 assert sha(project/row['source'])==row['sha256'],name+' source'
 base=project/'.lake/build/lib/lean'/pathlib.Path(*name.split('.'))
 for ext,want in row['facets'].items():assert sha(pathlib.Path(str(base)+ext))==want,name+ext
work=pathlib.Path(tempfile.mkdtemp(prefix='patchelf-alloc-layout-replay-'))
for name in ['SyncLayout.lean','GeometryProbe.lean','Audit.lean']:
 assert sha(here/name)==r['files'][name],name
 shutil.copy2(here/name,work/name)
env=os.environ.copy(); env['LEAN_PATH']=str(work)
def run(name,args):
 result=subprocess.run([str(a.lake.resolve()),'env','lean',*args],cwd=project,env=env,capture_output=True,text=True)
 (work/name).write_text(result.stdout+result.stderr)
 assert result.returncode==0,(work/name,result.returncode)
run('compile.log',['--root='+str(work),'-DwarningAsError=true',str(work/'SyncLayout.lean'),'-o',str(work/'SyncLayout.olean')])
run('audit.log',['-DwarningAsError=true',str(work/'Audit.lean')])
run('probe.log',['-DwarningAsError=true','--run',str(work/'GeometryProbe.lean'),str(a.input.resolve()),r['request']])
assert (work/'probe.log').read_text()==(here/'geometry-final.log').read_text()
assert 'all-owned standard-axiom audit: 8' in (work/'audit.log').read_text()
assert sha(a.input)==r['input']['sha256'],'input mutated'
print(work)
