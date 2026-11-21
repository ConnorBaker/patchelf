"""Recover only the historical flag module, then replay both IO equalities."""
import errno, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
sdk,current=map(lambda s:Path(s).resolve(),sys.argv[1:])
graph=json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))
records=json.loads((here/'checked.json').read_text())
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):return subprocess.check_output(['git','-C',here,'show','67ebc86f31a8fe78895b09354db19e3339d66e39:'+p])
with tempfile.TemporaryDirectory(prefix='osabi-old-flags-') as tmp:
    root=Path(tmp);out=root/'lean';out.mkdir()
    (root/'version').write_bytes(git('version'))
    needed=set()
    def visit(n):
        if n in needed:return
        for k in graph[n]['direct']: visit(k)
        needed.add(n)
    flags='Patchelf.CLI.Flags'
    visit(flags)
    for n in sorted(needed-{flags}):
        rel=Path(n.replace('.','/'));(out/rel).parent.mkdir(exist_ok=True,parents=True)
        for suffix,digest in {'.olean':graph[n]['artifact'],**graph[n]['facets']}.items():
            f=rel.with_suffix(suffix)
            assert h(current/f)==digest
            try:os.link(current/f,out/f)
            except OSError as exc:
                if exc.errno!=errno.EXDEV:raise
                shutil.copyfile(current/f,out/f)
    name=Path('Patchelf/CLI/Flags.lean');(out/name).write_bytes(git('lean/'+str(name)))
    env=dict(os.environ,LEAN_PATH=str(out),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
    got={}
    for line in subprocess.check_output(['lean','--deps',name],cwd=out,env=env,text=True).splitlines():
        f=Path(line)
        if not f.is_relative_to(sdk):got['.'.join(f.relative_to(out).with_suffix('').parts)]=h(f)
    assert got==graph[flags]['direct']
    subprocess.run(['lean','-DwarningAsError=true','-o',name.with_suffix('.olean'),name],cwd=out,env=env,check=True)
    assert h(out/name.with_suffix('.olean'))==records['Historical']['productFlags']
    subprocess.run([sys.executable,here/'replay.py',sdk,out,current],check=True)
