import hashlib,json,subprocess,pathlib,os
d=pathlib.Path(__file__).parent.resolve(); sdk=pathlib.Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
rec=[]
for n in ['free.elf.shared','free.elf.separate','provider.elf.prepared.shared','provider.elf.prepared.separate','same-index','other-index','free.elf','occupied.elf','provider.elf.prepared','provider.elf.occupied']:
 req='short' if n in ['same-index','other-index','provider.elf.prepared.shared','provider.elf.prepared.separate'] else 'long'
 p=subprocess.run([sdk/'lean','--run',d/'modes/PublicModeCases.lean',d/'inputs'/n,d/'inputs'/req,d/'inputs'/(n+'.out')],env=dict(os.environ,LEAN_PATH=str(d/'tier')),capture_output=True)
 rec.append({'name':n,'source':hashlib.sha256((d/'inputs'/n).read_bytes()).hexdigest(),'exit':p.returncode,'detail':(p.stderr+p.stdout).decode(),'results':{a:hashlib.sha256((d/'inputs'/(n+'.out'+a)).read_bytes()).hexdigest() for a in ['true','false'] if(d/'inputs'/(n+'.out'+a)).exists()}})
 (d/'outputs.json').write_text(json.dumps(rec,indent=2)+'\n');print(n,p.returncode,flush=True)
