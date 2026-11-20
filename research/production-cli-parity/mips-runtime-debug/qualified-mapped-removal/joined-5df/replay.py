"""Build the joined proof inputs in one directory and replay certified and native outputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

package = Path(__file__).resolve().parent
sha = lambda data: hashlib.sha256(data).hexdigest()
parser = argparse.ArgumentParser(description=__doc__)
for key in ['sdk','product','writer','out']:
    parser.add_argument('--' + key, type=lambda item: Path(item).resolve(), required=True)
args = parser.parse_args()
manifest = json.loads((package/'manifest.json').read_text())
def run(*argv, **kw):
    result = subprocess.run(argv, text=True, **kw)
    if result.returncode:
        raise RuntimeError(f"{argv[0]} failed with {result.returncode}\n{result.stdout or ''}{result.stderr or ''}")
    return result
def git(*argv):
    return run('git','-C',args.product,*argv,capture_output=True).stdout.strip()
if git('rev-parse','HEAD') != manifest['production'] or git('status','--porcelain','--untracked-files=no','--','.'):
    raise ValueError('supply an unmodified Lean tree at the registered production source commit')
version = run(args.sdk/'lean','--version',capture_output=True).stdout.strip()
if 'version 4.29.1' not in version:
    raise ValueError(version)
args.out.mkdir(parents=True, exist_ok=False)
sources = args.out/'proof'
sources.mkdir()
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [
    sources,args.product/'.lake/build/lib/lean',args.product/'.lake/packages/Cli/.lake/build/lib/lean']))
def lean(*argv):
    return run(args.sdk/'lean','-j1','-DmaxHeartbeats=200000','-DwarningAsError=true',*argv,
               cwd=sources,env=env,capture_output=True).stdout
def check(data, digest):
    if sha(data) != digest:
        raise ValueError(f'hash mismatch, expected {digest}, observed {sha(data)}')
    return data

artifacts = {}
for name, item in manifest['sources'].items():
    leaf = sources/(name+'.lean')
    leaf.write_bytes(check((package/item['path']).read_bytes(),item['sha256']))
    lean('-o',name+'.olean',leaf.name)
    artifacts[name] = sha((sources/(name+'.olean')).read_bytes())
audit = sources/'Audit.lean'
audit.write_text('import Certify\n' + ''.join(
    '#print axioms Patchelf.Elf.ClassView.MipsRemoval.' + name + '\n'
    for name in ['Available.removed','Available.effects','Available.file','Available.public','certified']))
axioms = lean(audit.name)
for line in axioms.splitlines():
    if 'depends on axioms' in line:
        items = line.split('[',1)[1].rstrip(']').split(', ')
        if set(items) - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError(line)

results = {}
for name, row in manifest['fixtures'].items():
    case = args.out/name
    case.mkdir()
    src = case/'INPUT'
    src.write_bytes(check(gzip.decompress((package/manifest['fixtures_root']/(name+'.elf.gz')).read_bytes()),row['input']))
    # Paths are passed in an environment variable to avoid generating Lean source from them.
    driver = sources/'Witness.lean'
    driver.write_text('import Certify\n#eval show IO Unit from do\n'
        '  let base ← IO.getEnv "MIPS_REMOVAL_CASE"\n'
        '  let some dir := base | throw (IO.userError "missing source case")\n'
        '  let d : System.FilePath := ⟨dir⟩\n'
        '  Patchelf.Elf.ClassView.MipsRemoval.checkFile (d / "INPUT") (d / "certified")\n')
    env['MIPS_REMOVAL_CASE'] = str(case)
    lean(driver.name)
    run(args.writer,'--remove-needed','libfoo.so','--output','OUT','INPUT',cwd=case)
    native = (case/'OUT').read_bytes()
    check(native,row['output'])
    if (case/'certified').read_bytes() != native or sha(src.read_bytes()) != row['input']:
        raise ValueError(name)
    results[name] = sha(native)
receipt = dict(lean=version,product=manifest['production'],writer=sha(args.writer.read_bytes()),
               artifacts=artifacts,axioms=axioms,actual_outputs=results)
(args.out/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(results,indent=2))
