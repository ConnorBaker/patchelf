"""Read the candidate interpreter's live map, DYNAMIC program header, and page permissions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1"
PREFIX = "b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241"
EXPECTED = "$ORIGIN/../lib"

def rows(b):
    start = struct.unpack_from("<Q", b, 32)[0]
    stride, count = struct.unpack_from("<HH", b, 54)
    return [(i, struct.unpack_from("<IIQQQQQQ", b, i)) for i in range(start, start+stride*count, stride)]

def sha(b):
    return hashlib.sha256(b).hexdigest()

def run(argv):
    return subprocess.run(argv, env={"PATH": os.defpath,"LC_ALL": "C"}, capture_output=True,
                          text=True, timeout=12)

def check(original, prefix, bash):
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    initial, moved = original.read_bytes(), prefix.read_bytes()
    assert sha(initial) == SOURCE and sha(moved) == PREFIX
    # Explicitly opt in to nominal PT_GNU_RELRO containment of the relocated DYNAMIC table.
    relro, = [(i, row) for i, row in rows(moved) if row[0] == 0x6474e552]
    _, dynamic = next((i, row) for i, row in rows(moved) if row[0] == 2)
    pos, (typ, flags, off, va, pa, fs, ms, align) = relro
    delta = va - dynamic[3]
    assert 0 < delta <= off and dynamic[3] + dynamic[6] <= va + ms
    more = bytearray(moved)
    struct.pack_into("<IIQQQQQQ", more, pos, typ, flags, off-delta, va-delta, pa-delta, fs+delta, ms+delta, align)
    # Give unchanged bootstrap code the same real table and pool pointer as the program header.
    old = next(r for _,r in rows(initial) if r[0] == 2)
    assert dynamic[5] <= old[5]
    both = bytearray(moved)
    both[old[2]:old[2]+dynamic[5]] = moved[dynamic[2]:dynamic[2]+dynamic[5]]
    results = {}
    with tempfile.TemporaryDirectory(prefix="elf-roles-") as tmp:
        app = Path(tmp)
        interpreter = app/"ld"
        guest = app/"observe"
        cc = shutil.which("cc")
        subprocess.run([cc, "-Wall", "-Werror", "-O2", HERE/"guest.c", "-o",guest,
                        f"-Wl,--dynamic-linker,{interpreter}",f"-Wl,-rpath,{original.parent}"],check=True)
        shell = bytearray(bash.read_bytes())
        _, interp = next((i,r) for i,r in rows(shell) if r[0]==3)
        at, length = interp[2], interp[5]
        payload = os.fsencode(interpreter) + b"\0"
        assert len(payload) <= length
        assert Path(os.fsdecode(bytes(shell[at:at+length]).split(b'\0')[0])).resolve() == original.resolve()
        shell[at:at+length] = payload.ljust(length,b"\0")
        shell_file=app/"bash"
        shell_file.write_bytes(shell)
        shell_file.chmod(0o755)
        for name, image in [("original",initial),("prefix",moved),("nominal_relro",more)]:
            interpreter.write_bytes(image)
            interpreter.chmod(0o755)
            explicit, kernel = run([interpreter,guest]), run([guest])
            assert explicit.returncode == kernel.returncode == 0 and explicit.stdout == kernel.stdout, (name,explicit,kernel)
            observations = [r.split(" ",3) for r in kernel.stdout.splitlines()]
            assert observations == [["link_map","0x3fe18","r--p","(absent)"],
                                    ["program_header", "0x3fe18" if name=="original" else "0x3ea30",
                                     "r--p","(absent)" if name=="original" else EXPECTED]]
            args = ["--noprofile","--norc","-c",'echo "$BASH_VERSION";exit 43']
            explicit_bash, kernel_bash = run([interpreter,shell_file,*args]),run([shell_file,*args])
            assert explicit_bash.returncode == kernel_bash.returncode == 43 and explicit_bash.stdout == kernel_bash.stdout
            items = [r for _,r in rows(image)]
            d = next(r for r in items if r[0]==2)
            rel=next(r for r in items if r[0]==0x6474e552)
            nominal = rel[3]<=d[3] and d[3]+d[6]<=rel[3]+rel[6]
            assert nominal == (name!="prefix")
            results[name] = dict(sha256=sha(image),live=observations,nominal_dynamic_in_relro=nominal,
                                 bash_exit=kernel_bash.returncode,bash_stdout=kernel_bash.stdout.rstrip())
        interpreter.write_bytes(both)
        for argv in ([interpreter,guest],[guest],[interpreter,shell_file,"--version"],[shell_file,"--version"]):
            failed = run(argv)
            assert failed.returncode == 127 and "info[DT_RUNPATH] == NULL" in failed.stderr, failed
        results["both_tables_runpath"] = dict(sha256=sha(both), exit=127, diagnostic=failed.stderr.strip())
    return results

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("original","prefix","bash"):
        ap.add_argument(n,type=Path)
    args=ap.parse_args()
    print(json.dumps(check(args.original,args.prefix,args.bash),indent=2))
