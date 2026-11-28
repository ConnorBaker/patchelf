"""Ablate either projected directory in FirstPath's publication theorem.

Run with a built theory directory and the stock tests/no-rpath-prebuild directory.
The ordinary choose? supplies each original plan. A supplementary metadata write is
a legal Plan value; this test makes no claim that bind? emits that modified plan.
"""
from pathlib import Path
import subprocess
import sys
import tempfile

theory, stock = (Path(arg).resolve() for arg in sys.argv[1:])
source = (theory / "ElfTheory/FirstPathPublication.lean").read_text()
prefix = source[:source.index("private theorem ok_of_some")]
guard = "g.programs = p.programs ∧ g.sections = p.sections ∧"
assert prefix.count(guard) == 1
prefix = (prefix.replace("import ElfTheory.FirstPath\n", "import ElfTheory.FirstPathPublication\n")
          .replace("def Plan.capacity (p", "def rest (omitPrograms : Bool) (p")
          .replace(guard, "(if omitPrograms then g.sections = p.sections else g.programs = p.programs) ∧")
          .replace("instance (p : Plan", "instance (omitPrograms : Bool) (p : Plan")
          .replace("p.capacity g", "rest omitPrograms p g").replace("unfold Plan.capacity", "unfold rest")
          .replace("all_goals infer_instance", "all_goals first | infer_instance | split <;> infer_instance"))

replay = r"""
-- Each format has two observed alignments and an unobserved physical address.
def rowControl (f : Format) : Bool := Id.run do
  for pg in [false,true] do
    let raw := ByteArray.mk (Array.replicate (f.stride pg) (0 : UInt8))
    let read := fun b => (readEntry f raw.size pg 0 b).toOption
    let some old := read raw | return false
    unless read (emit raw [f.putWord 0 (f.rowAlignment pg) 256]) == some {old with alignment := 256} do return false
    if pg then
      let b := emit raw [f.putWord 0 f.physical 256]
      unless read b == some old && (f.read b f.physical f.width).toOption == some 256 do return false
  return true

def inspect (src : ByteArray) : Option Bool := do
  let p ← choose? src "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let f := p.original.root.f
  let s ← p.original.root.sections.find? fun r =>
    r.kind == 1 && r.alignment > 1 && r.base != p.pool.base && r.base != p.tail.base
  let i ← p.original.root.programs.find? (·.kind == 3)
  let a := i.base + f.physical
  let old ← (f.read src a f.width).toOption
  let writes := [([],false), ([f.putWord s.base (f.rowAlignment false) 1],false),
    ([f.putWord i.base (f.rowAlignment true) (if i.alignment = 1 then 2 else 1)],true),
    ([f.putWord i.base f.physical (if old = 0 then 1 else 0)],true)]
  let seen ← writes.mapM fun (more,omitPrograms) => do
    let q := {p with metadata := p.metadata ++ more}
    let g ← ((directory q).run (stage q)).toOption
    let fresh ← Removal.original? q.output true
    guard (q.permitted && decide (rest omitPrograms q g))
    return (g.sections == q.sections, g.programs == q.programs, decide (q.Matches fresh),
      (f.read q.output a f.width).toOption == some old)
  return seen == [(true,true,true,true),(false,true,false,true),(true,false,false,true),(true,true,true,false)]
end ElfTheory.FirstPath

def main (args : List String) : IO Unit := do
  for wide in [true,false] do
    for big in [true,false] do
      unless ElfTheory.FirstPath.rowControl ⟨wide,big⟩ do throw (IO.userError "row control")
  for file in args do
    unless ElfTheory.FirstPath.inspect (← IO.FS.readBinFile file) == some true do throw (IO.userError file)
    IO.println s!"{file}: baseline, section alignment, segment alignment, raw p_paddr verified"
"""
with tempfile.TemporaryDirectory() as tmp:
    module = Path(tmp) / "Review.lean"
    module.write_text(prefix + replay)
    inputs = [stock / ("no-rpath-" + arch) for arch in ("amd64", "i386", "mips", "mipsel")]
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", module, *inputs],
                   cwd=theory, check=True)
