"""Contrast the effective provider rename with the particular same-path command."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("original", "lean", "interfaces", "editor"):
    parser.add_argument(name, type=Path)
parser.add_argument("--guest", nargs=4, metavar=("REFERENCE","QEMU","SYSROOT","LIBRARIES"), type=Path)
args = parser.parse_args()
src = args.original.read_bytes()
assert hashlib.sha256(src).hexdigest() == "654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
assert src[7] == 0 and src.count(b"$ORIGIN/a\0") == 2
variants = {
    "source": src,
    "linux-abi": src[:7]+bytes([3])+src[8:],
    "other-search-path": src.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"),
}
with tempfile.TemporaryDirectory() as work:
    files = []
    for name, data in variants.items():
        path = Path(work)/name
        path.write_bytes(data)
        files.append(path)
    trial = subprocess.run([args.lean,Path(__file__).with_name("RequestDomain.lean")],
                           env=dict(os.environ,LEAN_PATH=str(args.interfaces.resolve()),
                                    PACKAGE_DOMAIN_INPUTS="\n".join(map(str,files))),check=True,
                           text=True,capture_output=True)
    expected = [f"(some {name}): rename=true, combined={str(name != 'other-search-path').lower()}" for name in variants]
    assert trial.stdout.splitlines() == expected, trial.stdout
    print(trial.stdout,end="")
    for path in files:
        dst = Path(work)/"delivered"
        dst.write_bytes(b"sentinel")
        proc = subprocess.run([args.editor,"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",
                               "VER_2","--output",dst,path],capture_output=True)
        assert path.read_bytes() == variants[path.name]
        assert proc.returncode == int(path.name == "other-search-path"), proc.stderr
        if proc.returncode == 0:
            found = subprocess.check_output([args.editor,"--print-rpath",dst]).rstrip(b"\n")
            needed = subprocess.check_output([args.editor,"--print-needed",dst]).splitlines()
            assert found == b"$ORIGIN/a" and b"VER_2" in needed
        else:
            assert proc.stderr.strip() == b"patchelf: distinct runtime DYNAMIC rows require another placement"
            assert dst.read_bytes() == b"sentinel"
        print(path.name,"native",proc.returncode,hashlib.sha256(dst.read_bytes()).hexdigest(),
              *proc.stderr.decode().strip().splitlines())

    if args.guest:
        reference, qemu, sysroot, libraries = args.guest
        (Path(work)/"a").mkdir()
        for name, lib in [("libchoice.so","old.so"),("VER_2","both.so")]:
            shutil.copyfile(libraries/lib,Path(work)/"a"/name)
        for path in files:
            for label, editor in [("reference",reference),("candidate",args.editor)]:
                dst = Path(work)/"app"
                dst.write_bytes(b"sentinel")
                proc = subprocess.run([editor,"--set-rpath","$ORIGIN/a","--replace-needed",
                                       "libchoice.so","VER_2","--output",dst,path],capture_output=True)
                assert proc.returncode == int(label == "candidate" and path.name == "other-search-path")
                if proc.returncode:
                    assert dst.read_bytes() == b"sentinel"
                    print(path.name,label,"refused")
                    continue
                dst.chmod(0o755)
                env = {k:v for k,v in os.environ.items() if not k.startswith(("LD_", "QEMU_"))}
                code = subprocess.run([qemu,"-L",sysroot,dst],env=env,capture_output=True).returncode
                linked_path = subprocess.check_output([reference,"--print-rpath",dst]).strip()
                linked_libs = subprocess.check_output([reference,"--print-needed",dst]).splitlines()
                expected_guest = ((127,127,127) if path.name == "other-search-path" else
                                  (35,127,35) if label == "reference" else (88,88,127))
                assert (code, linked_path, linked_libs) == (expected_guest[0], b"$ORIGIN/a", [b"VER_2"])
                print(path.name,label,"guest",code,"printed",linked_path,linked_libs)
                for libname, expected_code in zip(("libchoice.so","VER_2"), expected_guest[1:]):
                    live = Path(work)/"a"/libname
                    missing = live.with_suffix(".withdrawn")
                    live.rename(missing)
                    try:
                        gone = subprocess.run([qemu,"-L",sysroot,dst],env=env,capture_output=True)
                        assert gone.returncode == expected_code
                        print(path.name,label,"without",libname,gone.returncode)
                    finally:
                        missing.rename(live)

        # Construct a witness for the previously refused source. Each bit chooses
        # whether to change the last character of one source path occurrence.
        changed = next(path for path in files if path.name == "other-search-path")
        renamed = Path(work)/"renamed"
        subprocess.run([args.editor,"--replace-needed","libchoice.so","VER_2",
                        "--output",renamed,changed],check=True)
        baseline = renamed.read_bytes()
        spans = [i for i in range(len(baseline)) if baseline.startswith(b"$ORIGIN/b\0",i)]
        assert spans == [4117,20501]
        assert b"$ORIGIN/a\0" not in changed.read_bytes()
        for mask in range(4):
            data = bytearray(baseline)
            for bit,start in enumerate(spans):
                if mask & (1 << bit):
                    data[start+len(b"$ORIGIN/")] = ord("a")
            out = Path(work)/"constructed"
            out.write_bytes(data)
            out.chmod(0o755)
            printed = subprocess.check_output([reference,"--print-rpath",out]).strip()
            assert printed == (b"$ORIGIN/a" if mask & 1 else b"$ORIGIN/b")
            for eager in (False,True):
                run = subprocess.run([qemu,"-L",sysroot,*(["-E","LD_BIND_NOW=1"] if eager else []),out],
                                     env=env,capture_output=True)
                assert run.returncode == (88 if mask & 2 else 127), (mask,run.stderr)
            print("constructed",mask,"printed",printed,"guest lazy/eager",run.returncode,
                  "sha256",hashlib.sha256(data).hexdigest())
