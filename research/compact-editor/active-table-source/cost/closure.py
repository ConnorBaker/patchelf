"""Compare a payload-length renderer with the frozen ordinary placement."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import subprocess

repo = Path(__file__).resolve().parents[4]
release = json.loads(subprocess.check_output(["git", "-C", repo, "show",
    "b5a1a742d:research/compact-editor/resolution-note/repeat/direct-named-path.json"]))
assert subprocess.check_output(["lean", "--version"], text=True).strip() == release["sdk"]
product = repo/"editor/.lake/build/lib/lean"
interfaces = hashlib.sha256()
for file in sorted(product.rglob("*.olean")):
    interfaces.update(file.relative_to(repo/"editor").as_posix().encode() + bytes(1) +
                      hashlib.sha256(file.read_bytes()).digest())
assert interfaces.hexdigest() == release["bindings"]["product_interfaces"]
source = subprocess.check_output(["git", "-C", repo, "show", "dcf73c108:editor/Editor/Dynamic.lean"], text=True)
original = source[source.index("def freshPlace ("):source.index("private def Image.placementReads")].strip()
args = "(src : ByteArray) (n : Nat)"
kind = "Nat × Nat × Writes"
render = original.replace("def freshPlace (src payload : ByteArray)", "def gather " + args +
    " (finish : (ByteArray → " + kind + ") → α)")
render = render.replace(": E (" + kind + ") := do", ": Except String α := do")
render = render.replace("payload.size", "n")
first = render.index("  let appended :=")
tail = render[first:].splitlines()
assert len(tail) == 3 and tail[-1].startswith("  return ")
render = render[:first] + "  return finish fun payload =>\n" + "\n".join(
    "  " + line.replace("return (", "(") for line in tail) + "\n"

wrapper = (original[:original.index(" := do")].replace("def freshPlace", "def wrapped") +
    " :=\n  gather src payload.size (· payload) ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue")
print("frozen selected placement and closure with public wrapper, physical lines:",
      len(original.splitlines()), len(render.splitlines()) + len(wrapper.splitlines()), flush=True)

code = """import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
namespace Editor.Dynamic
open private require unique mapped E from Editor.Dynamic
open Header
namespace OpaquePlacement
""" + render + wrapper + """
theorem ordinary (src body ps ss md support spans alignment page extra wr residue) :
    wrapped src body ps ss md support spans alignment page extra wr residue =
      freshPlace src body ps ss md support spans alignment page extra wr residue := rfl
private def zero : ByteArray := ⟨#[0]⟩
private def one : ByteArray := ⟨#[1]⟩
private def constant (_ : ByteArray) : Writes := [(0,zero)]
private def echo (body : ByteArray) : Writes := [(0,body)]
example : zero.size = one.size ∧ constant zero = echo zero ∧
    preserves zero [⟨0,1⟩] (constant one) = true ∧
    preserves zero [⟨0,1⟩] (echo one) = false := ⟨rfl,rfl,rfl,rfl⟩
end OpaquePlacement
end Editor.Dynamic
#print axioms Editor.Dynamic.OpaquePlacement.ordinary
"""

with TemporaryDirectory(prefix="patchelf-placement-closure-") as scratch:
    path = Path(scratch)
    (path/"OpaquePlacement.lean").write_text(code)
    env = dict(os.environ)
    imports = [path,repo/"editor/.lake/build/lib/lean",repo/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str,imports))
    for cmd in (["lean","-DwarningAsError=true","-o","OpaquePlacement.olean","OpaquePlacement.lean"],
                ["leanchecker","--fresh","OpaquePlacement"]):
        subprocess.run(cmd,cwd=path,env=env,check=True)
