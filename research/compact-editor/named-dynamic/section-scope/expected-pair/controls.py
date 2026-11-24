"""Run the maintained GNU object and page-election package checks on identical files."""
import ast
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
REPO=Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
sys.path.insert(0,str(REPO/'editor/tests'))
import comparison

fd,strict,historical,editor=(Path(x).resolve() for x in sys.argv[1:])
joined=editor/'.lake/build/bin/patchelf'
q=REPO/'research/compact-editor/shared-path-inventory/source-capacity/retired-extents'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def public(argv,**kw):
    result=original(argv,**kw)
    if Path(argv[0])!=joined:return result
    baseline=Path(argv[argv.index('--output')+1]).read_bytes() if '--output' in argv else None
    for tool in (fd,strict):
        args=list(argv)
        args[0]=tool
        if baseline is not None:
            alternate=Path(argv[argv.index('--output')+1]).with_name('alternate.so')
            args[args.index('--output')+1]=alternate
        shadow=original(args,**kw)
        assert (shadow.returncode,shadow.stdout,shadow.stderr)==(result.returncode,result.stdout,result.stderr)
        if baseline is not None:assert alternate.read_bytes()==baseline
    return result
original=comparison.run
with tempfile.TemporaryDirectory() as temp:
    work=Path(temp)
    clang=comparison.upstream(work)
    comparison.libraries(work)
    comparison.run=public
    comparison.retired_object(clang,joined,work)
    print('4 and 14 retained bytes on original GNU object, kept and bare, whole file exact on all three')
    # Use the existing full first-winner proof probe against the paired writer.
    stage=work/q.relative_to(REPO);stage.mkdir(parents=True)
    (stage/'Stage.lean').write_bytes((q/'Stage.lean').read_bytes())
    subprocess.run(['git','apply',q/'expected-pair/stage.patch'],cwd=work,check=True)
    src=(q/'replay.py').read_text()
    module=ast.parse(src)
    [method]=[m for m in module.body if isinstance(m,ast.FunctionDef) and m.name=='fallback_cases']
    import struct
    def run(*args,cwd=None):return public(list(args),cwd=cwd,text=False).stdout
    ctx=dict(run=run,struct=struct,selected=historical,candidate=joined,
             editor=editor,here=stage,sys=sys,digest=digest)
    exec(compile(ast.Module(body=[method],type_ignores=[]),str(q/'replay.py'),'exec'),ctx)
    ctx['fallback_cases'](work)
