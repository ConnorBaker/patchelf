"""Use a disposable executable in PATH to distinguish first write from retry or rollback."""
from pathlib import Path
import hashlib, os, subprocess
def exercise(work,src,root,env,lean):
    shims=work/'shim';shims.mkdir()
    record=work/'chmod-calls'
    fake=shims/'chmod'
    fake.write_text('''#!/usr/bin/env python3
import hashlib, os, sys
from pathlib import Path
dest=Path(sys.argv[-1])
with open(os.environ['PATCHELF_TEST_CHMOD_LOG'],'a') as f:
    print(*sys.argv[1:-1],dest.name,hashlib.sha256(dest.read_bytes()).hexdigest(),file=f)
Path(os.environ['PATCHELF_TEST_CHMOD_CAPTURE']).write_bytes(dest.read_bytes())
dest.write_bytes(b"after first write\\n")
print("injected chmod failure",file=sys.stderr)
sys.exit(79)
''')
    fake.chmod(0o755)
    isolated=env|{'PATH':str(shims)+':'+env['PATH'],'PATCHELF_TEST_CHMOD_LOG':str(record),'PATCHELF_TEST_CHMOD_CAPTURE':str(work/'captured')}
    results={}
    for existing in [True,False]:
        dest=work/('existing' if existing else 'fresh')
        if existing:dest.write_bytes(b'previous')
        cmd=[lean,'--run',root/'TypedRun.lean','rows','bare',src,dest,'sampled','','0','0']
        r=subprocess.run(cmd,cwd=root,env=isolated,capture_output=True,text=True)
        calls=record.read_text().splitlines() if record.exists() else []
        sha=hashlib.sha256(dest.read_bytes()).hexdigest()
        results[dest.name]=[r.returncode,r.stdout,r.stderr,sha,calls]
        if existing:assert (r.returncode,calls,sha)==(0,[],'f20a37d51b1293402e7dd686420276b53eab9a9434d75ee9189616c58fba12ba')
        else:
            assert r.returncode==1 and 'injected chmod failure' in r.stderr and len(calls)==1
            assert calls[0]=='+x -- fresh '+results['existing'][3]
            assert dest.read_bytes()==b'after first write\n' and (work/'captured').read_bytes()==(work/'existing').read_bytes()
    return results
