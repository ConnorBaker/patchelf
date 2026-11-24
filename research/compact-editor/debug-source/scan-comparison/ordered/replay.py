"""Compare three readers at one commit, including the registered public proof clients."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[2]
REPO = RESEARCH.parents[1]
REPEAT = RESEARCH/'resolution-note/repeat'
BINDINGS = json.loads((HERE/'bindings.json').read_text())
FIXED = BINDINGS['fixed_origin']+':research/compact-editor/shared-path-inventory/no-clobber/fixed-origin/'
BASE = BINDINGS['editor']
EXECUTABLES = BINDINGS['binary_sha256']

def run(*args, **kw):
    return subprocess.run(list(args), check=True, **kw)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def clients(out, editor, variant, batteries):
    release = runpy.run_path(str(REPEAT/'replay.py'))['read_release']('singleton-name')
    tool = Path('Batteries/Tactic/OpenPrivate.lean')
    (out/tool.parent).mkdir(parents=True)
    (out/tool).write_bytes(subprocess.check_output(['git', '-C', batteries, 'show', f"{release['batteries']}:{tool}"]))
    for name in ('OneInput', 'Snapshot', 'Published'):
        shutil.copyfile(REPEAT/(name+'.lean'), out/(name+'.lean'))
    for name in ('multi-input', 'clear-nodeflib', 'one-input'):
        run('patch', '--batch', '--fuzz=0', '-s', 'Published.lean', REPEAT/(name+'.patch'), cwd=out)
    for name, path in [('FlagFile', 'package-options'), ('ClearedWord', 'clear-version')]:
        shutil.copyfile(RESEARCH/path/(name+'.lean'), out/(name+'.lean'))
    run('patch', '--batch', '--fuzz=0', '-s', '-p1', '-i', RESEARCH/'raw-provider/component-split/file-proofs.patch', cwd=out)
    for f in out.glob('*.lean'):
        f.write_text(f.read_text().replace('if_true', 'ite_true').replace('if_false', 'ite_false'))
    for p in release['client_patches']:
        run('patch', '--batch', '--fuzz=0', '-s', '-p0', '-i', REPEAT/p, cwd=out)
    for m, p in release['additional_proofs'].items():
        shutil.copyfile(REPEAT/p, out/(m+'.lean'))
    for m, digest in release['proof_sources'].items():
        assert sha(out/(m+'.lean')) == digest, m
    for m in ('FixedOrigin','Tags'):
        (out/(m+'.lean')).write_bytes(subprocess.check_output(['git','-C',REPO,'show',FIXED+m+'.lean']))
    zero, succ = {'baseline': ('scanWords','scanWords'), 'dense': ('orderedZero','orderedSucc'), 'stream': ('rangeZero','rangeSucc')}[variant]
    if variant != 'baseline':
        t = out/'Tags.lean'
        t.write_text(t.read_text().replace('simp [scanWords]', f'simp [{zero}]').replace('rw [scanWords] at', f'rw [{succ}] at'))
        s = (HERE/'Equal.lean').read_text()
        # Pin the historical recursive function used in the compatibility theorem.
        original = subprocess.check_output(['git','-C',REPO,'show',BASE+':editor/Editor/Dynamic.lean'],text=True)
        body = original[original.index('def scanWords'):original.index('def wordsIn')].split('\n',1)[1].strip()
        assert body.replace('scanWords', 'original') in s
        (out/'Equal.lean').write_text(s)
    names = [str(tool.with_suffix('')), *release['proof_lines'], 'FixedOrigin', 'Tags']
    imports = ['Published','FlagFile','ClearedWord','Editor.SearchPath.FirstProvider',*release['audit_imports'],'Tags']
    roots = ['CommandLaw.build_same','CommandLaw.build_deferred','CommandLaw.noDefaultLib_existing','CommandLaw.printBefore','selected_word','FirstProvider.first_shrink',*release['additional_roots'],'FixedOrigin.retained','FixedOrigin.retainedTags']
    if variant != 'baseline':
        names.append('Equal'); imports.append('Equal')
        roots += ['StoppedComparison.equal','StoppedComparison.publicReader']
    expected = BINDINGS['registered_root_names'] + BINDINGS['fixed_origin_root_names']
    if variant != 'baseline':
        expected += BINDINGS['comparison_root_names']
    assert roots == expected
    (out/'Audit.lean').write_text(''.join(f'import {m}\n' for m in imports)+''.join(f'#print axioms {r}\n' for r in dict.fromkeys(roots)))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,editor/'.lake/build/lib/lean'])))
    for m in [*names,'Audit']:
        args = ['lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean']
        if m != 'Audit':
            run(*args,cwd=out,env=env)
            continue
        result = run(*args,cwd=out,env=env,stdout=subprocess.PIPE,text=True)
        lines = result.stdout.splitlines()
        assert len(lines) == len(set(roots))
        for line,root in zip(lines,dict.fromkeys(roots)):
            assert line.startswith(f"'{root}' depends on axioms: [") and line.endswith(']')
            assert line.split('[')[-1][:-1].split(', ') == BINDINGS['audited_axioms']
        print(variant,result.stdout,end='',flush=True)
    run('leanchecker','--fresh','Audit',cwd=out,env=env)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--time',action='store_true')
    cli.add_argument('--algebra',action='store_true',help='also rebuild the list-based proofs of prefix framing and skipping')
    cli.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    args=cli.parse_args()
    assert BINDINGS['sdk'] in subprocess.check_output(['lean','--version'],text=True)
    with tempfile.TemporaryDirectory(prefix='patchelf-ordered-stop-') as tmp:
        w=Path(tmp)
        for variant,digest in EXECUTABLES.items():
            with tempfile.TemporaryFile() as archive:
                run('git','archive',BASE,'editor',cwd=REPO,stdout=archive)
                archive.seek(0)
                run('tar','xf','-',cwd=w,stdin=archive)
            editor=w/'editor'
            if variant!='baseline':
                run('patch','-p1','--batch','--fuzz=0','-s','-i',HERE/(variant+'.patch'),cwd=editor)
            run('lake','build','patchelf','Editor.TerminalRow','Editor.SearchPath.FirstProvider',cwd=editor)
            binary=w/variant
            shutil.copy2(editor/'.lake/build/bin/patchelf',binary)
            assert sha(binary)==digest
            clients(w/(variant+'-proof'),editor,variant,args.batteries)
            if variant == 'dense' and args.algebra:
                run('patch','-p1','--batch','--fuzz=0','-s','-i',HERE/'prefix-algebra.patch',cwd=editor)
                run('lake','build','patchelf','Editor.TerminalRow',cwd=editor)
                assert sha(editor/'.lake/build/bin/patchelf') == digest
                clients(w/'dense-list-proofs',editor,variant,args.batteries)
        if args.time:
            for n in [8,65536,262144]:
                for kind,flags,src in [('lib',['-fPIC','-shared'],'int answer(void) {return 37;}'),
                    ('app',['-fPIE','-pie'],'#include <stdio.h>\nint main(void) { return puts("relocated") < 0; }')]:
                    name=kind+str(n)+('.so' if kind=='lib' else '')
                    run('gcc','-x','c','-',*flags,f'-Wl,--spare-dynamic-tags={n}','-o',name,cwd=w,input=src,text=True)
            run(sys.executable,HERE/'timing.py',cwd=w)
if __name__ == '__main__':
    main()
