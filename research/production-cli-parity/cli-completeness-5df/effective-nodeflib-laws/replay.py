#!/usr/bin/env python3
"""Compile the one proof leaf against the caller-selected coherent product."""
import argparse, hashlib, json, os, pathlib, subprocess
p=argparse.ArgumentParser()
p.add_argument('--sdk',type=pathlib.Path,required=True)
p.add_argument('--production',type=pathlib.Path,required=True,help='compiled lean/ directory')
p.add_argument('--out',type=pathlib.Path,required=True)
a=p.parse_args()
a.sdk=a.sdk.resolve(); a.production=a.production.resolve(); a.out=a.out.resolve()
a.out.mkdir(parents=True,exist_ok=False)
here=pathlib.Path(__file__).resolve().parent
receipt=json.loads((here/'receipt.json').read_text())
source=a.production/'Patchelf/Elf/ClassDynamicFlags.lean'
s=source.read_text()
block=s[s.index('def flagPositions'):s.index('/-- Select the same complete table')]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(block.encode())==receipt['helper_block_sha256'],'actual helper changed'
assert sha((here/'Ordered.lean').read_bytes())==receipt['proof_sha256'],'proof changed'
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[a.production/'.lake/build/lib/lean',a.production/'.lake/packages/Cli/.lake/build/lib/lean']))
lean=a.sdk/'bin/lean'
(a.out/'Ordered.lean').write_bytes((here/'Ordered.lean').read_bytes())
command=[str(lean),'-DwarningAsError=true','-o',str(a.out/'Ordered.olean'),str(a.out/'Ordered.lean')]
r=subprocess.run(command,cwd=a.out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(a.out/'build.log').write_text(r.stdout)
assert r.returncode==0,r.stdout
assert 'sorryAx' not in r.stdout
assert r.stdout.count('depends on axioms:')==12,r.stdout
r=subprocess.run([str(lean),'--deps',str(a.out/'Ordered.lean')],cwd=a.out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
(a.out/'deps.txt').write_text(r.stdout)
deps=[]
for line in r.stdout.splitlines():
    f=pathlib.Path(line)
    if f.is_file(): deps.append({'path':str(f),'sha256':sha(f.read_bytes())})
result={'status':'PASS','production_writer_sha256':sha(source.read_bytes()),'helper_block_sha256':sha(block.encode()),'proof_sha256':receipt['proof_sha256'],'olean_sha256':sha((a.out/'Ordered.olean').read_bytes()),'direct_compiler_dependencies':deps,'scope':'one fresh proof leaf on caller-supplied coherent product; no cold whole closure/native claim'}
(a.out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: 12 laws, one fresh proof leaf, standard axioms only')
