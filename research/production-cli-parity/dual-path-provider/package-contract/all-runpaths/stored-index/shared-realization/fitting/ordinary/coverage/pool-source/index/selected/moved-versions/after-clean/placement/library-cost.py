"""Count Mathlib's own source import cone at the compiler-matched release."""
import json
from pathlib import Path
import tempfile
import subprocess
import sys

repo,lean,result=sys.argv[1:]
pin="5e932f97dd25535344f80f9dd8da3aab83df0fe6"
cat=subprocess.Popen(["git","-C",repo,"cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
seen,other={},set()
scratch=tempfile.TemporaryDirectory(prefix="patchelf-mathlib-headers-")
source=Path(scratch.name)/"Source.lean"
parser=subprocess.Popen([lean,"--run",Path(__file__).with_name("Imports.lean"),source],
                        stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def imports(body):
    source.write_text(body)
    parser.stdin.write("parse\n");parser.stdin.flush()
    line=parser.stdout.readline()
    assert line,"Lean header parser failed"
    return line.split()
def visit(module):
    if module in seen:return
    cat.stdin.write((pin+":"+module.replace(".","/")+".lean\n").encode());cat.stdin.flush()
    head=cat.stdout.readline().split();assert head[1]==b"blob",module
    body=cat.stdout.read(int(head[2])).decode();assert cat.stdout.read(1)==b"\n"
    seen[module]=len(body.splitlines())
    for dependency in imports(body):
        if dependency.startswith("Mathlib."):visit(dependency)
        else:other.add(dependency)
visit("Mathlib.Data.Nat.Find");cat.stdin.close();assert cat.wait()==0
parser.stdin.close();assert parser.wait()==0
scratch.cleanup()
Path(result).write_text(json.dumps(dict(revision=pin,mathlib_modules=len(seen),
    mathlib_physical=sum(seen.values()),boundary=sorted(other),modules=seen),sort_keys=True,indent=1)+"\n")
