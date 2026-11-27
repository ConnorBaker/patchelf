"""Run on native AArch64 at the opt-in candidate revision (Lean toolchain on PATH)."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[2] / "theory"
sys.path.insert(0, str(THEORY / "tests"))
from table_extent import ENV, READERS, run, tags

NAME = "fresh-private.so"


def observe(file):
    return int(run(sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())", file).stdout)


def section_symbol(file):
    listing = run("readelf", "-sW", file).stdout.splitlines()
    row, = [s.split() for s in listing if s.split()[-1:] == [b".dynstr"] and b"SECTION" in s]
    return int(row[1], 16)


def check(d, previous):
    for name, value in [("base.so", 31), (NAME, 79)]:
        run("cc", "-shared", "-nostdlib", "-fPIC", "-Wl,-soname,"+name, "-x", "c", "-", "-o", d/name,
            input=f"int answer(void){{return {value};}}".encode())
    script = d/"reserve.ld"
    script.write_text("SECTIONS { HIDDEN(__package_scratch_begin = .); . += 128; "
                      "HIDDEN(__package_scratch_end = .); } INSERT AFTER .text;")
    src = d/"package.so"
    run("cc", "-shared", "-nostdlib", "-fPIC", "-Wl,-z,noseparate-code,-rpath,$ORIGIN,--hash-style=both,"
        "--spare-dynamic-tags=5,-z,now,-T,"+str(script), "-x", "c", "-", "-x", "none", d/"base.so", "-o", src,
        input=b'extern int answer(void); int call(void){return answer();}\n'
              b'__asm__(".section .rodata\\n.balign 8192\\n.byte 42\\n.previous");')
    symbols = {words[-1]: int(words[0],16) for line in run("nm", src).stdout.splitlines()
               if len(words := line.split()) == 3 and words[-1].startswith(b"__package_scratch_")}
    va, end = symbols[b"__package_scratch_begin"], symbols[b"__package_scratch_end"]
    raw = bytearray(src.read_bytes())
    ps, ss = READERS["rows"](raw)
    load, = [p for _,p in ps if p[0] == 1 and p[3] <= va < end <= p[3] + p[5]]
    lo = load[2]+va-load[3]
    # Defeat the old zero-tail placement with an unrelated byte outside this LOAD.
    raw[load[2]+load[5]] = 0xa5
    src.write_bytes(raw)
    grant = {"sha256": sha256(raw).hexdigest(), "pos": lo, "length": end-va}
    *_, pool = READERS["roots"](raw,ps,ss)
    width = len(pool) + len(NAME) + 1
    assert observe(src) == 31 and end-va == 128 and width < end-va
    assert section_symbol(src) == tags(src)[1]
    if previous:
        old = subprocess.run([previous,"--add-needed",NAME,"--output",d/"old",src], capture_output=True, env=ENV)
        assert old.returncode == 1 and not (d/"old").exists()

    def try_grant(label, length, held, expected_pos=None):
        assert sha256(src.read_bytes()).hexdigest() == grant["sha256"] and length <= grant["length"]
        dest = d/label
        p = subprocess.run(["lake","env","lean","--run",HERE/"GrantedAdd.lean",src,dest,NAME,
                            str(lo),str(length),str(held),"1"], cwd=THEORY, env=ENV, capture_output=True)
        if expected_pos is None:
            assert p.returncode == 1 and b"no licensed placement" in p.stderr and not dest.exists(), p.stderr
            return
        assert p.returncode == 0, p.stderr
        deps, ptr = tags(dest)
        assert deps == [NAME.encode(), b"base.so"] and ptr == va+expected_pos-lo and section_symbol(dest) == ptr
        assert dest.stat().st_size == src.stat().st_size and observe(dest) == 79
        assert dest.read_bytes()[held] == raw[held]

    try_grant("equal", width, lo, lo)
    try_grant("conflict", width, lo+1)
    try_grant("later", width+1, lo+1, lo+1)
    try_grant("short", width-1, lo)
    (d/NAME).rename(d/"withdrawn")
    assert observe(src) == 31
    lost = subprocess.run([sys.executable,"-c","import ctypes,sys; ctypes.CDLL(sys.argv[1])",d/"equal"],
                          env=ENV,capture_output=True)
    assert lost.returncode != 0 and NAME.encode() in lost.stderr
    print(json.dumps({"build_grant": grant, "pool_bytes": width, "file_bytes": len(raw), "calls": [31,79]}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, help="optional ordinary selected comparator")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-permitted-add-") as tmp:
        check(Path(tmp),args.before)
