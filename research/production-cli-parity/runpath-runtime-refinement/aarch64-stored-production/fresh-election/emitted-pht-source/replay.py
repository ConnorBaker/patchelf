#!/usr/bin/env python3
"""Exact warm-parent proof replay; never executes an ELF."""
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess,tempfile
p=argparse.ArgumentParser(); p.add_argument('--project',required=True,type=pathlib.Path)
p.add_argument('--lake',required=True,type=pathlib.Path); p.add_argument('--target',required=True,type=pathlib.Path)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent; project=a.project.resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=json.loads((here/'receipt.json').read_text()); target=a.target.resolve()
assert sha(target)==r['normal_target']['sha256']
assert subprocess.check_output(['git','-C',str(project),'rev-parse','--short=8','HEAD'],text=True).strip()==r['parent_git']
for name,row in json.loads(gzip.decompress((here/'parent-inputs.json.gz').read_bytes())).items():
 assert sha(project/row['source'])==row['sha256'],name+' source'
 base=project/'.lake/build/lib/lean'/pathlib.Path(*name.split('.'))
 for ext,want in row['facets'].items(): assert sha(pathlib.Path(str(base)+ext))==want,name+ext
work=pathlib.Path(tempfile.mkdtemp(prefix='patchelf-emitted-pht-replay-'))
geometry=here.parent/'allocating-layout-source'
assert sha(geometry/'SyncLayout.lean')==r['geometry_source_sha256']
shutil.copy2(geometry/'SyncLayout.lean',work/'SyncLayout.lean')
for name in r['files']:
 assert sha(here/name)==r['files'][name],name
 if name.endswith('.lean'):shutil.copy2(here/name,work/name)
env=os.environ.copy(); env['LEAN_PATH']=str(work)
def run(log,args):
 q=subprocess.run([str(a.lake.resolve()),'env','lean',*args],cwd=project,env=env,capture_output=True,text=True)
 (work/log).write_text(q.stdout+q.stderr); assert q.returncode==0,(work/log,q.returncode)
for name in ['SyncLayout','ActualEncodedPHT','ClassScalarRead','ProgramCodecBridge','ReadWindowProbe','BackingProbe']:
 run(name+'.log',['--root='+str(work),'-DwarningAsError=true',str(work/(name+'.lean')),'-o',str(work/(name+'.olean'))])
run('audit.log',['-DwarningAsError=true',str(work/'AuditRead.lean')])
run('backing.log',['-DwarningAsError=true','--run',str(work/'BackingProbe.lean'),str(target),str(work/'duplicate.elf')])
assert (work/'backing.log').read_text()==(here/'backing-probe.log').read_text()
assert sha(work/'duplicate.elf')==r['countertarget']['sha256']
assert sha(target)==r['normal_target']['sha256']
print(work)
