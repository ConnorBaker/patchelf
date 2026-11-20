"""Freshly compile/audit exact d531 NoDefaultLib against one coherent SDK parent."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p = argparse.ArgumentParser()
for name in ('repo', 'sdk', 'parent_imports', 'out'):
    p.add_argument('--'+name.replace('_','-'), type=Path, required=True)
a = p.parse_args(); a.out.mkdir(parents=True, exist_ok=False)
packet = Path(__file__).resolve().parent
source = subprocess.check_output(['git','-C',a.repo,'show',
    'd53197a7ed6bf015e7990c9715de2b172ac89cce:lean/Patchelf/Elf/Ops/NoDefaultLib.lean'])
sha = lambda data: hashlib.sha256(data).hexdigest()
assert sha(source) == 'cae77cabcea0a7a6d1b1e81ebc98c8517ad57c2a5538e05ed367a48bf79a88c3'
assert source.endswith(b'\n')
root = a.out/'source'; leaf = root/'Patchelf/Elf/Ops/NoDefaultLib.lean'
leaf.parent.mkdir(parents=True); leaf.write_bytes(source)
imports = a.out/'imports'; parents = {}
for name in ('Layout','Basic','StringSection','DynamicSection','SymbolSection','AuxSections',
             'InterpSection','ValidElfFile','ObservableCombinators'):
    base = a.parent_imports/'Patchelf/Elf'/name
    assert base.with_suffix('.olean').is_file(), name
    for src in base.parent.glob(name+'.*'):
        if src.is_file():
            dst = imports/src.relative_to(a.parent_imports); dst.parent.mkdir(parents=True,exist_ok=True)
            dst.symlink_to(src.resolve()); parents[str(src)] = sha(src.read_bytes())
env = {'PATH':os.defpath,'LC_ALL':'C','LEAN_PATH':str(imports.resolve())}
lean = str(a.sdk/'bin/lean')
def run(label, args):
    proc = subprocess.run([lean,*map(str,args)],env=env,capture_output=True)
    (a.out/(label+'.log')).write_bytes(proc.stdout+proc.stderr)
    return proc.returncode
output = imports/'Patchelf/Elf/Ops/NoDefaultLib.olean'; output.parent.mkdir(parents=True,exist_ok=True)
assert run('compile',['--root='+str(root.resolve()),leaf,'-o',output]) == 0
assert run('audit',[packet/'AuditModule.lean']) == 0
variant = a.out/'without-contextual/Patchelf/Elf/Ops/NoDefaultLib.lean'
variant.parent.mkdir(parents=True); variant.write_bytes(source.replace(b'  simp +contextual\n',b'  simp\n'))
negative = run('without-contextual',['--root='+str((a.out/'without-contextual').resolve()),variant])
assert negative != 0
old = subprocess.check_output(['git','-C',a.repo,'show',
    'e399c7705e09b1c5e084fa7c75ee8d7a4c203a20:lean/Patchelf/Elf/Ops/NoDefaultLib.lean'])
oldroot = a.out/'six-line-source'; oldleaf = oldroot/'Patchelf/Elf/Ops/NoDefaultLib.lean'
oldleaf.parent.mkdir(parents=True); oldleaf.write_bytes(old)
oldout = a.out/'six-line-artifacts/NoDefaultLib.olean'; oldout.parent.mkdir()
assert run('six-line',['--root='+str(oldroot.resolve()),oldleaf,'-o',oldout]) == 0
assert oldout.read_bytes() == output.read_bytes()
assert oldout.with_suffix('.ir').read_bytes() == output.with_suffix('.ir').read_bytes()
assert oldout.with_suffix('.olean.private').read_bytes() != output.with_suffix('.olean.private').read_bytes()
assert all(sha(Path(path).read_bytes()) == digest for path,digest in parents.items())
result = {'compiler_version':subprocess.check_output([lean,'--version'],env=env,text=True).strip(),
          'compiler_sha256':sha(Path(lean).read_bytes()),'source':sha(source),'final_newline':True,'compile_exit':0,'audit_exit':0,
          'without_contextual_exit':negative,'parents':parents,
          'six_line_artifacts':{f.name:sha(f.read_bytes()) for f in oldout.parent.glob('NoDefaultLib.*')},
          'artifacts':{f.name:sha(f.read_bytes()) for f in output.parent.glob('NoDefaultLib.*')}}
(a.out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'compile':0,'audit':0,'without_contextual':negative}))
