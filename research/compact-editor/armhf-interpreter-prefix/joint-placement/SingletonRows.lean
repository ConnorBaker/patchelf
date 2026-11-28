import RoleRead
import ElfPairExtent
open Editor.Header ElfTheory
namespace SingletonRows

/-- Ordered, fully decoded program headers outside the single growing LOAD. -/
def nonLoads (ps : Array Entry) := ps.toList.filter (·.kind != 1)

theorem singleton_rows (p : FirstPath.Plan src name) (pub : p.Published) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      nonLoads f.root.programs = nonLoads p.original.root.programs := by
  obtain ⟨f,matched⟩ := pub
  refine ⟨f, f.selected, ?_⟩
  rw [matched.1,congrArg nonLoads p.loc.split]
  change ((p.loc.pre ++ p.loc.row :: p.loc.post).toArray.toList.filter _) =
    ((p.loc.pre ++ p.loc.old :: p.loc.post).toArray.toList.filter _)
  have one : p.loc.row.kind = 1 := p.loc.active.1
  simp [one, p.loc.active.1]

def check (input : String) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let some o := Removal.original? src true | throw (IO.userError "original")
  let interp ← IO.ofExcept (Editor.Interpreter.named src)
  let orig := PathRole.interpreters src o.root.programs
  unless orig == (some interp,some interp,some interp) do throw (IO.userError "original interpreters differ")
  let some base := FirstPath.choose? src path | throw (IO.userError "prior singleton")
  unless !((Addition.setPath? src path false).isSome) && FirstPath.set? src path false == some base.output do
    throw (IO.userError "first-RUNPATH entry did not select the EOF writer")
  let some paired := ElfPairExtent.edit? src path interp | throw (IO.userError "paired writer")
  let target := some (PathRole.target o path (some orig))
  for (label,file) in [("singleton",base.output),("pair",paired)] do
    IO.FS.writeBinFile (input++"."++label) file
    let some fresh := Removal.original? file true | throw (IO.userError "fresh")
    let some p := fresh.root.programs.find? (·.kind == 3) | throw (IO.userError "INTERP")
    let fits := PathRole.read file (some orig) == target
    let rows := nonLoads fresh.root.programs == nonLoads o.root.programs
    IO.println s!"{label} bytes={file.size} roles={fits} rows={rows} interpFile={p.file.pos} interpVA={p.va}"
    unless fits && rows == (label == "singleton") do throw (IO.userError "expected opposite row retention")
end SingletonRows

def main : List String → IO Unit | [path] => SingletonRows.check path | _ => throw (IO.userError "input")
