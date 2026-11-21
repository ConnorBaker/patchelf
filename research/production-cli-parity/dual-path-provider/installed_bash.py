"""Exercise search-path edits and relocation of a copy of an installed Nix Bash."""
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import dynamic, paths

ORIGINAL = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
NEW = "$ORIGIN/../lib"


def run_checked(cmd, env=None):
    return subprocess.check_output(cmd, env=env, stderr=subprocess.STDOUT)


def guest(exe):
    version = run_checked([exe, "--noprofile", "--norc", "-c", 'printf %s "$BASH_VERSION"'],
                          env={"LC_ALL":"C"}).decode()
    trace = run_checked([exe], env={"LC_ALL":"C", "LD_TRACE_LOADED_OBJECTS":"1"}).decode()
    resolved = {r.split(" => ")[0].strip(): str(Path(r.split(" => ")[1].split(" (")[0]).resolve())
                for r in trace.splitlines() if " => " in r}
    package = exe.parent.parent.resolve()
    providers = {name: Path(resolved[name]) for name in ("libdl.so.2", "libc.so.6")}
    selected = {name: path.is_relative_to(package) for name, path in providers.items()}
    identities = {name: ("<package>/" + str(path.relative_to(package)) if selected[name] else str(path))
                  for name, path in providers.items()}
    return {"version":version, "local_providers":selected, "resolved":identities}


def check(editor, source):
    original = source.read_bytes()
    assert hashlib.sha256(original).hexdigest() == ORIGINAL
    [(tag, path)] = paths(original)
    assert tag == 29
    rows, _ = dynamic(original)
    first_null = next(i for i,r in enumerate(rows) if r[1] == 0)
    assert rows[first_null+1][1] == 0
    idx = next(r[2] for r in rows if r[1] == 29)
    records = []
    for duplicate in [False,True]:
        with TemporaryDirectory() as tmp:
            root = Path(tmp); pkg=root/"pkg"; (pkg/"bin").mkdir(parents=True); (pkg/"lib").mkdir()
            for name in ("libdl.so.2","libc.so.6"):
                shutil.copyfile(Path(path)/name, pkg/"lib"/name)
            src = root/"before"; buf=bytearray(original)
            if duplicate: struct.pack_into("<qQ",buf,rows[first_null][0],29,idx)
            src.write_bytes(buf)
            out=pkg/"bin/bash"; observations=[]
            for stage, flags in [("retag",["--force-rpath","--set-rpath",path]),("set",["--set-rpath",NEW])]:
                if stage == "retag":
                    run_checked([editor,*flags,"--output",out,src])
                else:
                    # Use the original again so the two requests have identical original owners.
                    out.unlink()
                    run_checked([editor,*flags,"--output",out,src])
                out.chmod(0o755)
                observations.append({"stage":stage,"sha256":hashlib.sha256(out.read_bytes()).hexdigest(),
                                     "paths":paths(out.read_bytes()),"guest":guest(out)})
            moved=root/"moved"; pkg.rename(moved)
            observations.append({"stage":"moved","guest":guest(moved/"bin/bash")})
            assert src.read_bytes()==buf and source.read_bytes()==original
            assert all(item["guest"]["version"]=="5.3.20(1)-release" for item in observations)
            assert all(all(item["guest"]["local_providers"].values()) for item in observations[1:])
            assert observations[1]["guest"]["resolved"] == observations[2]["guest"]["resolved"]
            exe = moved/"bin/bash"
            run_checked([editor, "--force-rpath", "--set-rpath", NEW, exe])
            forced = guest(exe)
            assert all(value == (not duplicate) for value in forced["local_providers"].values())
            assert forced["version"] == observations[-1]["guest"]["version"]
            observations.append({"stage":"forced_after_move", "paths":paths(exe.read_bytes()), "guest":forced})
            if not duplicate:
                libdir = moved/"lib"
                (libdir/"objects").mkdir()
                local_name = libdir/"libdl.so.2"
                local_name.rename(libdir/"objects/provider.so")
                local_name.symlink_to("objects/provider.so")
                indirect = guest(exe)
                assert indirect["resolved"]["libdl.so.2"] == "<package>/lib/objects/provider.so"
                observations.append({"stage":"symlinked_local_provider", "guest":indirect})
            records.append({"duplicate":duplicate,"source":hashlib.sha256(buf).hexdigest(),"runs":observations})
    return records


if __name__ == "__main__":
    src=Path(sys.argv[1]).resolve()
    print(json.dumps({hashlib.sha256(Path(e).read_bytes()).hexdigest():check(Path(e).resolve(),src)
                      for e in sys.argv[2:]},indent=2))
