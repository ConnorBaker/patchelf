from pathlib import Path
import os,sys,subprocess as sp,time,json,tarfile,shutil,gzip,hashlib
D=Path(__file__).parent;S=Path(os.environ['PROOF_SDK']);R=Path('/home/connorbaker/Packages/patchelf-lean-rebased');env=dict(os.environ,PATH=str(S)+':'+os.environ['PATH'],PREFIX_INPUT=str(D/'public/original.elf'))
while not (D/'build-result.json').exists():time.sleep(.3)
b=json.load(open(D/'build-result.json'));assert not b['failed'] and not b['blocked'],b
with (D/'audit.log').open('wb') as f:sp.run([sys.executable,D/'audit.py'],env=env,stdout=f,stderr=sp.STDOUT,check=True)
print('AUDIT+13KERNELS PASS',flush=True)
# Run literal/source controls concurrently with the small exact retry evaluator.
p=sp.Popen([sys.executable,D/'focus.py',R,D,S],env=env,stdout=(D/'focus.log').open('wb'),stderr=sp.STDOUT)
Q=D/'retry';W=Q/'joined'
with tarfile.open(Q/'inputs.tar.gz') as t:t.extractall(Q,filter='data')
shutil.copyfile(Q/'PublicationCases.lean',W/'PublicationCases.lean');e=dict(env,LEAN_PATH=str(W));x=sp.run([S/'lean','-DwarningAsError=true','-o','PublicationCases.olean','PublicationCases.lean'],cwd=W,env=e,stdout=sp.PIPE,stderr=sp.STDOUT);(Q/'final-cases.log').write_bytes(x.stdout);assert x.returncode==0,x.stdout.decode();assert x.stdout==(Q/'cases.log').read_bytes();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();expected=json.load(open(Q/'results.json'));assert all(sha(Q/('normal-'+n))==h for n,h in expected['outputs'].items());(D/'retry-control.json').write_text(json.dumps(dict(case_log_equal_b192=True,output_hashes_equal_b192=True,normal_commands=5,original_checks=10,outputs=expected['outputs']),indent=2)+'\n');print('RETRY5+10 PASS',flush=True)
W=D/'public/joined';e=dict(env,LEAN_PATH=str(W))
for cmd,name in [([S/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],'cache-default.log'),([S/'leanchecker','CacheDefault'],'cache-default-kernel.log')]:
 x=sp.run(cmd,cwd=W,env=e,stdout=sp.PIPE,stderr=sp.STDOUT);(D/'public'/name).write_bytes(x.stdout);assert x.returncode==0,x.stdout.decode()
assert p.wait()==0,(D/'focus.log').read_text();print('ALL CONTROLS PASS',flush=True)
