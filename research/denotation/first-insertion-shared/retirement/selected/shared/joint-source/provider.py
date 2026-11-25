"""Exercise both search path modes on a private package with an alternative provider."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

controls = runpy.run_path(str(Path(__file__).parent/"controls/check.py"))
p = controls["p"]


def full_stdout(work, binary, src):
    cases = []
    original = p["sha"](src)
    for buffered in (True,False):
        prefix = [] if buffered else ["stdbuf","-o0"]
        for report in ([],["--print-rpath"],["--print-needed"]):
            target = work/"writable-copy"
            shutil.copyfile(src,target)
            target.chmod(0o755)
            with open("/dev/full","wb",buffering=0) as sink:
                run = subprocess.run([*prefix,binary,*report,*p["path"],*p["flags"],target],
                    stdout=sink,stderr=subprocess.PIPE)
            digest = p["sha"](target)
            failure = bool(report) and not buffered
            assert run.returncode == int(failure) and (digest == original) == failure
            assert (b"no space left on device" in run.stderr) == failure
            cases.append(dict(buffered=buffered,report=report,status=run.returncode,
                stderr=run.stderr.decode(),file=digest))
    return dict(source=original,cases=cases)


def replay(work, binary):
    sources = controls["prepare"](work,binary)
    src = sources["align32-spare0"]
    pkg = work/"package"
    override = work/"environment"
    override.mkdir()
    system = p["support"]["installed"].PROVIDERS["old"].resolve()
    p["run"](binary,"--set-soname",p["soname"],"--output",override/p["soname"],system)
    needed = p["run"](binary,"--print-needed",src).stdout
    cases = []
    for force in (False,True):
        for abi in (False,True):
            digests = []
            for printed in (False,True):
                args = ["--force-rpath"] if force else []
                if abi: args += ["--set-os-abi","Linux"]
                if printed:
                    if abi: args.append("--print-os-abi")
                    args += ["--print-rpath","--print-needed"]
                args += p["path"]+p["flags"]+["--output",pkg/"app",src]
                edit = subprocess.run([binary,*args],capture_output=True,check=True,umask=0o027)
                assert edit.stdout == ((b"System V\n" if abi else b"")+b"\n"+needed if printed else b"")
                moved = pkg.rename(work/"moved")
                app = moved/"app"
                assert app.stat().st_mode & 0o777 == 0o750 and app.read_bytes()[7] == (3 if abi else 0)
                rows = p["support"]["table"](app)[1][:2]
                assert rows[0][0] == (15 if force else 29) and rows[1] == (0x6ffffffb,2048)
                assert p["run"](binary,"--print-rpath",app).stdout == (p["path"][1]+"\n").encode()
                versions = []
                for extra in ([],[str(override)]):
                    env = {"LC_ALL":"C","LD_LIBRARY_PATH":":".join(extra+[p["support"]["libdir"]])}
                    run = p["run"](app,env=env)
                    version,state = run.stdout.decode().splitlines()
                    assert version == ("1.3 anchor" if extra and not force else "1.3.2 anchor"),version
                    assert "debug=1/1 same_slot=1" in state and "flags=0/2048" in state
                    versions.append(version)
                digest = p["sha"](app)
                digests.append(digest)
                cases.append(dict(force=force,abi=abi,printed=printed,rows=rows,normal_and_override=versions,
                    mode=oct(app.stat().st_mode & 0o777),stdout=edit.stdout.decode(),sha256=digest))
                app.unlink()
                moved.rename(pkg)
            assert digests[0] == digests[1]
    return dict(native=p["sha"](binary),source=p["sha"](src),private=p["sha"](pkg/"private"/p["soname"]),
        system=p["sha"](system),renamed=p["sha"](override/p["soname"]),cases=cases,full_stdout=full_stdout(work,binary,sources["fixed-1"]))


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-provider-") as tmp:
        print(json.dumps(replay(Path(tmp),Path(sys.argv[1]).resolve(strict=True)),indent=2))
