"""Check frozen parent, then rebuild only four affected modules and comparison."""
import argparse,pathlib,json,hashlib,os,shutil,subprocess,gzip
p=argparse.ArgumentParser();p.add_argument('--production',type=pathlib.Path,required=True);p.add_argument('--lean',required=True);p.add_argument('--cli-imports',required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;out=a.out.resolve();out.mkdir(exist_ok=False);src=out/'source';imports=out/'imports';src.mkdir();imports.mkdir();parent=json.loads((here/'parent.json').read_text())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def copy(f,g):
 g.parent.mkdir(parents=True,exist_ok=True)
 try:os.link(f,g)
 except OSError:shutil.copy2(f,g)
for name,r in parent['modules'].items():
 rel=pathlib.Path(*name.split('.'));source=a.production/rel.with_suffix('.lean');artifact=a.production/'.lake/build/lib/lean'/rel.with_suffix('.olean')
 assert sha(source)==r['sourceSha256'] and sha(artifact)==r['artifactSha256'],name
 for f in artifact.parent.glob(artifact.stem+'.*'):copy(f,imports/f.relative_to(a.production/'.lake/build/lib/lean'))
version=a.production.parent/'version';assert sha(version)==parent['versionSha256'];shutil.copy2(version,out/'version')
changed=['Patchelf/Elf/MappedPathSet','Patchelf/CLI/PathOccurrences','Patchelf/CLI/Flags','Patchelf/Main']
for name in changed:
 rel=pathlib.Path(name);target=src/rel.with_suffix('.lean');target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(a.production/rel.with_suffix('.lean'),target)
 for f in (imports/rel).parent.glob(rel.name+'.*'):f.unlink()
r=subprocess.run(['patch','-p1'],input=gzip.decompress((here/'MappedPathSet.patch.gz').read_bytes()),cwd=src,capture_output=True);(out/'patch.log').write_bytes(r.stdout+r.stderr);assert not r.returncode
for name in ['ObservedEquivalence','Audit']:shutil.copy2(here/(name+'.lean'),src/(name+'.lean'))
env={**os.environ,'LEAN_PATH':str(imports)+':'+a.cli_imports};records=[]
for name in changed+['ObservedEquivalence','Audit']:
 source=src/(name+'.lean');cmd=[a.lean,'-DwarningAsError=true','--root='+str(src),'-o',str(imports/(name+'.olean')),str(source)]
 r=subprocess.run(cmd,env=env,capture_output=True);log=out/(pathlib.Path(name).name+'.log');log.write_bytes(r.stdout+r.stderr);records.append(dict(argv=cmd,exit=r.returncode,sourceSha256=sha(source),log=str(log)))
 (out/'build.json').write_text(json.dumps(records,indent=2)+'\n');assert not r.returncode,log
print('PASS102 exact parent source/artifact hashes; four fresh modules + equivalence + axiom audit; no native build')
