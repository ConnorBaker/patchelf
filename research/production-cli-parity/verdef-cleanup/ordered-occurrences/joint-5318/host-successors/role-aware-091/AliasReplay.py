from pathlib import Path
import argparse, hashlib, json, os, subprocess
p=argparse.ArgumentParser(description='Replay the actual lower and public qualifier on a changed DT_JMPREL authority.')
for flag in ('true','out','parent-binary','binary','parent-project','project','parent-imports','imports','lean'):p.add_argument('--'+flag,type=Path,required=True)
a=p.parse_args();src=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(a.parent_binary)=='e513771425f1946848a7cd04139fe72fca3b988ba9333fd71909a141e57e2bf8'
assert sha(a.binary)=='2248afaea5d82aa2ee7b5285667e008ba3f3c9c8e96fd4802e4b902829ba2e07'
file=out/'selected-dynamic.elf';subprocess.run(['python3',src/'MakeAlias.py',a.true,file],check=True)
record={'input':sha(file),'seed':sha(a.true),'request_hex':'ff'}
for name,b,project,imports in [('previous',a.parent_binary,a.parent_project,a.parent_imports),('current',a.binary,a.project,a.imports)]:
 env={k:os.environ[k] for k in ('PATH','HOME')};env['ELF_INPUT']=str(file)
 env['LEAN_PATH']=os.pathsep.join(map(str,(imports.resolve(),project.resolve()/'.lake/build/lib/lean',project.resolve()/'.lake/packages/Cli/.lake/build/lib/lean')))
 probe=subprocess.run([a.lean,src/'SourceProbe.lean'],env=env,text=True,capture_output=True,check=True)
 output=out/(name+'.out');run=subprocess.run([os.fsencode(b),b'--set-rpath',b'\xff',b'--output',os.fsencode(output),os.fsencode(file)],capture_output=True)
 assert sha(file)==record['input']
 assert (name=='previous')==(run.returncode==0)==output.exists()
 assert ('source admission succeeded' if name=='previous' else 'source relocation range lacks planned support') in probe.stdout
 record[name]={'binary':sha(b),'qualification':probe.stdout.strip(),'exit':run.returncode,'stderr':run.stderr.decode(),'out':sha(output) if output.exists() else None}
(out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
