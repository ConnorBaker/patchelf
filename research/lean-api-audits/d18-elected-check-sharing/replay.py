#!/usr/bin/env python3
"""Fresh comparison proofs and fixtures; never builds a native editor."""
import argparse,hashlib,json,os,pathlib,subprocess,tarfile
p=argparse.ArgumentParser();p.add_argument('--lean',required=True);p.add_argument('--candidate',required=True,type=pathlib.Path);p.add_argument('--output',required=True,type=pathlib.Path);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;prod=a.candidate.resolve();work=a.output.resolve();work.mkdir(parents=True,exist_ok=False)
record=json.loads((here/'receipt.json').read_text())
for name,facts in record['sources'].items():
 data=(here/name).read_bytes();assert hashlib.sha256(data).hexdigest()==facts['sha256'],name;(work/name).write_bytes(data)
archive=here/'fixtures.tar.xz';assert hashlib.sha256(archive.read_bytes()).hexdigest()==record['fixtures_sha256']
with tarfile.open(archive) as t:t.extractall(work/'fixtures',filter='data')
for name,sha in json.loads((here/'fixtures.json').read_text()).items():assert hashlib.sha256((work/'fixtures'/name).read_bytes()).hexdigest()==sha,name
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,[work,prod/'.lake/build/lib/lean',prod/'.lake/packages/Cli/.lake/build/lib/lean']))
# Verify all source members of the actual compiler-selected shipping cone.
import gzip
inventory=json.loads(gzip.decompress((here/'inventory.json.gz').read_bytes()))
for name,facts in inventory['modules'].items():assert hashlib.sha256((prod/name).read_bytes()).hexdigest()==facts['new_sha256'],name
for name in ['Compare','Occurrences']:
 r=subprocess.run([a.lean,'-DwarningAsError=true','-o',str(work/(name+'.olean')),str(work/(name+'.lean'))],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(work/(name+'.log')).write_bytes(r.stdout);assert r.returncode==0,name
for name,args in [('Controls',[str(work/'fixtures/sources'),str(work/'fixtures/targets')]),('Counter',[str(work/'fixtures/counter.so')])]:
 r=subprocess.run([a.lean,'--run',str(work/(name+'.lean')),*args],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(work/(name+'.log')).write_bytes(r.stdout);assert r.returncode==0,name
print('PASS two all-input comparison modules, 72 paired reader inputs, arbitrary-role counter')
