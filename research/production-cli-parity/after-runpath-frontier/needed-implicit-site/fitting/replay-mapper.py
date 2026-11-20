"""Rebuild the inherited changed mapper using its original compiler setup and its native C command."""
from pathlib import Path
import json
import shlex
import subprocess
import sys

target = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
output.mkdir(exist_ok=True)
relative = Path("Patchelf/Elf/ClassPages")
lib = Path(".lake/build/lib/lean")
ir = Path(".lake/build/ir")
def recorded(file, name):
    trace = json.loads((target / file).read_bytes())["log"][0]["message"]
    tokens = shlex.split(trace)
    first = next(i for i, token in enumerate(tokens) if token.endswith("/bin/" + name))
    return tokens[first:]

lean = recorded(lib / relative.with_suffix(".trace"), "lean")
original = Path(lean[1]).parents[2]
assert (target / relative.with_suffix(".lean")).read_bytes() == Path(lean[1]).read_bytes()
for i, arg in enumerate(lean):
    if arg in ("-o", "-i", "-c"):
        lean[i+1] = str(output / Path(lean[i+1]).name)
subprocess.run(lean, check=True, cwd=original)
for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ilean", ".c"):
    actual = target / (ir if ext == ".c" else lib) / Path(str(relative) + ext)
    assert (output / ("ClassPages"+ext)).read_bytes() == actual.read_bytes(), ext
obj = ir / Path(str(relative)+".c.o.export")
cc = recorded(Path(str(obj) + ".trace"), "clang")
assert Path(cc[cc.index("-o")+2]).read_bytes() == (output / "ClassPages.c").read_bytes()
cc[cc.index("-o")+1] = str(output / obj.name)
subprocess.run(cc, check=True, cwd=original)
assert (output / obj.name).read_bytes() == (target / obj).read_bytes()
