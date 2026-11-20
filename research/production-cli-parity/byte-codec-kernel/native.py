"""Paired native operations. Every input and output has a distinct path."""
from pathlib import Path
from hashlib import sha256
import json, os, shutil, subprocess, sys
root=Path(sys.argv[1]); builds=[Path(x).resolve() for x in sys.argv[2:]]
def digest(p): return sha256(p.read_bytes()).hexdigest()
def run(*xs, env=None): return subprocess.check_output(xs,env=env,stderr=subprocess.STDOUT).decode()
answers=[]
for name,build in zip(('parent','candidate'),builds,strict=True):
    folder=root/name
    folder.mkdir(parents=True)
    exe=build/'.lake/build/bin/patchelf'; cases=folder/'cases'
    cases.mkdir()
    checks={}
    for case in ('00-parse-encode-identity','13-cli-set-rpath'):
        script=build/'tests/cases'/(case+'.sh')
        dst=cases/script.name; shutil.copyfile(script,dst)
        txt=run('sh',dst,env={**os.environ,'PATCHELF_BIN':str(exe)})
        files={p.name:digest(p) for p in (folder/'scratch'/case).iterdir() if p.is_file()}
        checks[case]={'output':txt,'files':files,'scriptSha256':digest(script)}
    for src in (Path('/usr/bin/true'),Path('/usr/bin/apt')):
        out=folder/(src.name+'.out')
        before=digest(src);run(exe,'--set-rpath','$ORIGIN/lib','--output',out,src)
        assert digest(src)==before
        assert run(exe,'--print-rpath',out)=='$ORIGIN/lib\n'
        assert '[$ORIGIN/lib]' in run('readelf','-dW',out)
        response=run(out,*(['--version'] if src.name=='apt' else []))
        checks[src.name]={'source':before,'output':digest(out),'native':response}
    answers.append({'executable':digest(exe),'checks':checks})
assert answers[0]['checks']==answers[1]['checks']
print(json.dumps(answers,indent=2))
