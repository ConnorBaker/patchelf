"""Run the previously registered literal and source controls against a single selected import tier."""
import os,sys,subprocess as sp,json,gzip,runpy,hashlib
from pathlib import Path
repo,d,sdk=map(lambda x:Path(x).resolve(),sys.argv[1:4]);w=d/'joined'
sub=sys.argv[4];t=d/('test-'+sub);t.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(w),PATH=f"{sdk}:{os.environ['PATH']}")
P='research/production-cli-parity/foreign-official-mips-pages/osabi-path/source-public/f664-mips'
Q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e'
def git(r,n):return sp.check_output(['git','-C',repo,'show',r+':'+n])
def load(r,p,n):
 f=t/n;f.write_bytes(git(r,p+'/'+n));return f
def checked(f,stdout,stderr=b''):
 r=sp.run([sdk/'lean',f],cwd=t,env=env,capture_output=True)
 (t/(f.stem+'.out')).write_bytes(r.stdout);(t/(f.stem+'.err')).write_bytes(r.stderr)
 assert (r.returncode,r.stdout,r.stderr)==(0,stdout,stderr),f
if sub=='i386':
 p='11818edcc'
 for n in ['ordinary.py','commands.json','StandaloneCases.lean','standalone.log']:load(p,Q,n)
 sp.run([sys.executable,t/'ordinary.py',t,w,sdk,repo],env=env,check=True)
 env['ELF_FILES']=str(t/'ordinary-fixtures')
 checked(t/'StandaloneCases.lean',(t/'standalone.log').read_bytes())
elif sub=='mips':
 inputs=t/'inputs';inputs.mkdir(exist_ok=True); f=load('ea309bee6',P,'fixtures.py')
 runpy.run_path(str(f))['fixtures'](repo,inputs);env['MIPS_REGRESSION']=str(inputs)
 checked(load('ea309bee6',P,'Regression.lean'),git('767ddd454',P+'/final-0834265e/cases.log'),git('767ddd454',P+'/final-0834265e/cases.stderr'))
elif sub=='bare':
 p='e0dd91530';s=P+'/final-0834265e/standalone-set'
 rev='8d7683ef2f9375d7602b9f435108fb4ffeab51ae';q='research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode'
 for n in ['fixtures.py','provider-prepared.gz','inputs.json']:load(rev,q,n)
 ins=t/'inputs';ins.mkdir(exist_ok=True)
 sp.run([sys.executable,t/'fixtures.py',repo,ins],check=True,capture_output=True)
 g={};exec(git(rev,q+'/replay.py').decode().split('def main(t):')[0],g)
 files=ins/'fixtures';special=ins/'special';files.mkdir(exist_ok=True);special.mkdir(exist_ok=True)
 for f in list(ins.iterdir()):
  if f.is_file():f.rename(files/f.name)
 for n in ['split-order','two-active','watch-high','watch-low']:(special/n).write_bytes(g['prepare']((files/'free.elf').read_bytes(),n))
 outs=t/'outputs';outs.mkdir(exist_ok=True)
 for driver,log in [('FinalCases.lean','cases.log'),('ActualStandalone.lean','actual.log')]:
  f=load(p,s,driver);f.write_text(f.read_text().replace('"../inputs"',json.dumps(str(ins))).replace('"../outputs"',json.dumps(str(outs))))
  checked(f,git(p,s+'/'+log))
  if driver.startswith('Final'):assert {f.name:hashlib.sha256(f.read_bytes()).hexdigest()for f in outs.iterdir()}==json.loads(git(p,s+'/output-hashes.json'))
else:raise ValueError(sub)
print('PASS',sub)
