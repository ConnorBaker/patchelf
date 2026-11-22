"""Recheck the three discriminating ordinary CLI decisions on an authenticated 7a42 command."""
import argparse
import hashlib
from pathlib import Path
import runpy
import subprocess
import tempfile

def check(repo, editor):
    with tempfile.TemporaryDirectory(prefix="three-ordinary-reback-") as dest:
        d=Path(dest)
        runpy.run_path(Path(__file__).parent/"replay.py")["fixtures"](repo,d)
        out=d/"out"
        for n,e in [("pageAlias","initial LOAD tail overlaps an owned output"),
                    ("equalAlias","incomplete path table"),("duplicate-spelling",None)]:
            original=(d/n).read_bytes()
            out.write_bytes(b"SENT")
            r=subprocess.run([editor,"--set-rpath","/x","--output",out,d/n],capture_output=True)
            assert (d/n).read_bytes()==original
            assert not r.stdout
            if e is not None:
                assert (r.returncode,r.stderr,out.read_bytes())==(1,("patchelf: "+e+"\n").encode(),b"SENT")
            else:
                assert (r.returncode,r.stderr)==(0,b"")
                b=out.read_bytes()
                assert hashlib.sha256(b).hexdigest()=="4ce0258f473305cddb7287b569c8608421c7b8070771276465b7cbcdd3516ec8"
                assert b[67233:67245]==b"/old\0\0\0"+bytes(5)
                assert b[133293:133306]==b"\0/old\0\0\0/x\0\0\0"
            print(n,r.returncode,r.stderr.decode().strip(),hashlib.sha256(out.read_bytes()).hexdigest())
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repo",type=Path);ap.add_argument("editor",type=Path)
    a=ap.parse_args();check(a.repo.resolve(),a.editor.resolve())
