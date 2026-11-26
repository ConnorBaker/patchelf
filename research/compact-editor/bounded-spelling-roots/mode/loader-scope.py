"""Run a linked RPATH package, convert the parent's tag, and vary the middle object's own RUNPATH."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "theory/tests"))
from needed_version import UPSTREAM, upstream
from path_policy import ENV, RPATH, RUNPATH, package, roots, run
from replacement_command import COMMAND


def guest(path):
    result = subprocess.run([path], cwd="/", env=ENV, capture_output=True)
    if result.returncode == 127:
        assert b"libleaf-path.so: cannot open shared object file" in result.stderr, result.stderr
    return result.returncode


def exercise(temp):
    root = temp / "installed"
    root.mkdir()
    parent = package(root)
    lib = root / "A"
    run("cc", "-fPIE", "-pie", "-Wl,--disable-new-dtags,-rpath,$ORIGIN/A", "-x", "c", "-",
        "-L" + str(lib), "-lmiddle-path", "-Wl,-rpath-link," + str(lib), "-o", parent,
        input=b"extern int middle(void); int main(void){return middle();}")
    text = b"$ORIGIN/A"
    raw = parent.read_bytes()
    paths, fields, _ = roots(raw)
    assert paths == [(RPATH,text)] and guest(parent) == 31
    operand, = [pos for tag,_,pos in fields if tag == RPATH]
    tagpos = operand - 8
    assert raw[tagpos:operand] == RPATH.to_bytes(8,"little")
    tools = {"lean": COMMAND, "upstream": upstream(temp)}
    for label, tool in tools.items():
        out = root / label
        run(tool, "--set-rpath", text, "--output", out, parent)
        out.chmod(0o755)
        assert run(tool, "--print-rpath", out).stdout == run(tool, "--print-rpath", parent).stdout == text+b"\n"
        assert roots(out.read_bytes())[0] == [(RUNPATH,text)]
        assert out.read_bytes() == raw[:tagpos]+RUNPATH.to_bytes(8,"little")+raw[operand:]
        assert guest(out) == 127
    moved = temp / "moved"
    root.rename(moved)
    assert [guest(moved / name) for name in [parent.name,*tools]] == [31,127,127]
    lib = moved / "A"
    middle = lib / "libmiddle-path.so"
    assert roots(middle.read_bytes())[0] == []
    run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,libmiddle-path.so,-rpath,$ORIGIN", "-x", "c", "-",
        "-L" + str(lib), "-lleaf-path", "-o", middle,
        input=b"extern int leaf(void); int middle(void){return leaf()+0;}")
    assert roots(middle.read_bytes())[0] == [(RUNPATH,b"$ORIGIN")]
    assert [guest(moved / name) for name in [parent.name,*tools]] == [31,31,31]
    return dict(glibc=os.confstr("CS_GNU_LIBC_VERSION"), upstream=UPSTREAM,
                tools={key:sha256(tool.read_bytes()).hexdigest() for key,tool in tools.items()},
                tag_offset=tagpos, no_middle_path=[31,127,127], middle_runpath=[31,31,31])


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-loader-scope-") as folder:
        print(json.dumps(exercise(Path(folder)), indent=2))
