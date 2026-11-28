"""Replay path and dependency edits on an installed Conda zstd package."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from needed_wire import tags
from replacement_command import COMMAND

ENV = {"PATH":"/usr/bin:/bin","LC_ALL":"C"}
OLD, ALIAS = b"libzstd.so.1", b"qz.so"
PAYLOAD = b"patchelf relocatable Conda package\n"*1000 + bytes(range(256))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, cwd=None, data=None, check=True):
    return subprocess.run(args,cwd=cwd,env=ENV,input=data,capture_output=True,check=check)


def paths(file):
    return re.findall(rb"\((RPATH|RUNPATH)\).*?\[(.*?)\]",run("readelf","-dW",file).stdout)


def check(root, prefix, theory, reference, require_fit, require_same_mode_fit):
    original, provider = prefix/"bin/zstd", prefix/"lib/libzstd.so.1"
    old = run(reference,"--print-rpath",original).stdout
    assert old == b"$ORIGIN/../lib\n" and OLD in tags(original)[0]
    assert paths(original) == [(b"RPATH",old.rstrip(b"\n"))]
    compressed = run(original,"-qc",data=PAYLOAD).stdout
    assert run(original,"-dqc",data=compressed).stdout == PAYLOAD
    receipt = dict(original_sha256=digest(original.read_bytes()),provider_sha256=digest(provider.read_bytes()),
                   payload_sha256=digest(PAYLOAD),compressed_sha256=digest(compressed),cases={})
    for label,tool in [("upstream",reference),("theory",theory)]:
        for path,force in [(b"../lib",False),(b"$ORIGIN/p",False),(b"$ORIGIN/p",True)]:
            key = " ".join([label]+(["--force-rpath"] if force else [])+[path.decode()])
            case = root/(label+("-resident" if path==b"../lib" else "-fresh")+("-forced" if force else ""))
            work = case/"original-prefix"
            (work/"bin").mkdir(parents=True)
            source, out = work/"bin/input", work/"bin/zstd"
            shutil.copy2(original,source)
            out.write_bytes(b"prior output")
            out.chmod(0o755)
            depdir = Path("lib") if path==b"../lib" else Path("bin/p")
            (work/depdir).mkdir()
            shutil.copy2(provider,work/depdir/ALIAS.decode())
            shutil.copy2(prefix/"lib/libz.so.1",work/depdir/"libz.so.1")
            flags = ["--force-rpath"] if force else []
            p = run(tool,"--print-rpath",*flags,"--set-rpath",path,"--replace-needed",OLD,ALIAS,
                    "--output",out,source,check=False)
            assert p.stdout == old and source.read_bytes() == original.read_bytes(), (path,p.stderr)
            if p.returncode:
                assert out.read_bytes() == b"prior output"
                required = require_same_mode_fit if force else require_fit
                assert label=="theory" and path==b"$ORIGIN/p" and not required, (key,p.stderr)
                receipt["cases"][key] = dict(exit=p.returncode,preserved_destination=True)
                continue
            moved = case/"moved-prefix"
            work.rename(moved)
            exe, cwd = moved/"bin/zstd", moved/"bin"
            assert run(reference,"--print-rpath",exe).stdout == path+b"\n"
            mode = b"RPATH" if force else b"RUNPATH"
            assert paths(exe) == [(mode,path)]
            assert tags(exe)[0] == [ALIAS if dep==OLD else dep for dep in tags(original)[0]]
            assert run(exe,"-qc",cwd=cwd,data=PAYLOAD).stdout == compressed
            assert run(exe,"-dqc",cwd=cwd,data=compressed).stdout == PAYLOAD
            other = run(exe,"-dqc",cwd=case,data=compressed,check=False)
            if path==b"../lib":
                assert other.returncode==127 and ALIAS in other.stderr
            else:
                assert other.returncode==0 and other.stdout==PAYLOAD
            (moved/depdir/ALIAS.decode()).unlink()
            missing = run(exe,"-dqc",cwd=cwd,data=compressed,check=False)
            assert missing.returncode==127 and ALIAS in missing.stderr and not missing.stdout
            receipt["cases"][key] = dict(exit=0,mode=mode.decode(),edited_sha256=digest(exe.read_bytes()),
                                         other_cwd_exit=other.returncode,withdrawn_exit=missing.returncode)
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, required=True, help="Conda prefix containing zstd and libzstd")
    parser.add_argument("--theory",type=Path,default=COMMAND)
    parser.add_argument("--upstream",type=Path,help="prebuilt pinned upstream patchelf")
    parser.add_argument("--require-fit",action="store_true",help="require the fresh path with RPATH to RUNPATH conversion")
    parser.add_argument("--require-same-mode-fit",action="store_true",help="require the fresh path preserving RPATH")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="conda-zstd-") as temp:
        root = Path(temp)
        cpp = args.upstream.resolve() if args.upstream else upstream(root)
        print(json.dumps(check(root,args.prefix.resolve(),args.theory.resolve(),cpp,
                               args.require_fit,args.require_same_mode_fit),indent=2))
