"""Exercise occupied DYNAMIC, absent and empty roles, and monotone alignment on the frozen product."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess
p=argparse.ArgumentParser()
for flag in ('true','out','project','imports','lean'):p.add_argument('--'+flag,type=Path,required=True)
a=p.parse_args();root=Path(__file__).resolve().parent.parent/'occupied-754';out=a.out.resolve();out.mkdir(parents=True,exist_ok=False);proof=out/'certified';proof.mkdir();inputs=out/'inputs'
subprocess.run(['python3',root/'absence.py',a.true,inputs],check=True)
env={k:os.environ[k] for k in ('PATH','HOME')};lib=a.project.resolve()/'.lake/build/lib/lean';env['LEAN_PATH']=os.pathsep.join(map(str,(a.imports.resolve(),lib,a.project.resolve()/'.lake/packages/Cli/.lake/build/lib/lean')))
env.update(ELF_FIXTURES=str(inputs),ELF_OUTPUT=str(proof));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert subprocess.check_output(['git','-C',a.project,'rev-parse','HEAD'],text=True).strip()=='caad499af441e7108402cb4fdd3e4e5f63b9fea0'
guard=subprocess.check_output([a.lean,'--run',root/'GuardCases.lean',inputs],env=env,text=True)
assert 'successfulPayloadEquality=some true; guard=Except.error "path edit misaligns a runtime relocation table"' in guard
assert 'unaligned-identical -> aligned-clone: successfulPayloadEquality=some true; guard=Except.ok ()' in guard
assert 'dangling-plt -> dangling-plt: successfulPayloadEquality=none; guard=Except.ok ()' in guard
assert 'partial-terminator: Except.error "unterminated dynamic table"' in guard
assert 'empty-plt:' in guard and '(23, 7, 0, 18446744073709551615, true)' in guard
result={'production':subprocess.check_output(['git','-C',a.project,'rev-parse','HEAD'],text=True).strip(),'binary':sha(a.project/'.lake/build/bin/patchelf'),'seed':sha(a.true),'guard':guard.splitlines(),'cases':{}}
statements=subprocess.check_output([a.lean,'-DwarningAsError=true',root/'PublicationCases.lean'],env=env,text=True)
for line in statements.splitlines():
 name,msg=line.split(': ',1);src=inputs/name;dst=out/(name+'.cli');digest=sha(src);run=subprocess.run([os.fsencode(a.project/'.lake/build/bin/patchelf'),b'--set-rpath',b'\xff',b'--output',os.fsencode(dst),os.fsencode(src)],capture_output=True);assert sha(src)==digest
 record={'input':digest,'qualification':msg,'native_exit':run.returncode,'native_stderr':run.stderr.decode(),'native_output':sha(dst) if dst.exists() else None}
 pub=proof/name
 if 'published' in msg:
  assert run.returncode==0 and sha(pub)==sha(dst);record['certified']=sha(pub)
 else:assert not pub.exists()
 result['cases'][name]=record
(out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
