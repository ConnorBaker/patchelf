import ElfTheory.FirstPath
open Editor Editor.Header ElfTheory Addition
local instance : DecidableEq ResolutionNote.NoteState := fun a b => inferInstanceAs (Decidable (a = b))

def predict (b n : ByteArray) (force := false) : Option {out // FirstPath.set? b n force = some out} := do
  let o ← Removal.original? b
  if gate : pathAction? b n force = some .invalidate then
    let ⟨(e,_k),plan⟩ ← ((ResolutionNote.erasure (fun _ _ _ => .ok []) b).toOption).attach
    let ⟨m,orig⟩ ← (OccurrenceErase.interpret b).attach
    let mid := emit b e
    let f ← Removal.original? mid
    let ⟨s,slot⟩ ← (PathFitting.acquire? mid f (pathSelection force).tag n).attach
    let ⟨sp,read⟩ ← (enrolled? f f.rows s.writes true false false).attach
    let ws := e ++ s.writes
    let ⟨as,held⟩ ← (Removal.subscribers? b o.root o.rows (targets ws)).attach
    let trace := (ResolutionNote.noteState mid.size).spans mid
    if eq : ResolutionNote.state (View.schedule b e) = OccurrenceErase.residual m ∧
        o.rows = f.rows ∧ o.tables = f.tables ∧ o.lines = f.lines ∧
        o.root.named.file = f.root.named.file ∧ o.root.runtime.va = f.root.runtime.va ∧
        LoadMapping.agrees o.root.programs f.root.programs then
      if permits : Ready force f s sp ∧ ((∀ a ∈ trace, a.stop ≤ mid.size) ∧ preserves mid trace s.writes) ∧
          (∀ a ∈ as, a.stop ≤ b.size) ∧ preserves b as ws then
        let ⟨res,r,t,l,d,v,g⟩ := eq
        let h := invalidate_fitting o gate e plan orig res f r t l d v g s slot read permits.1 permits.2.1 held
          permits.2.2.1 permits.2.2.2
        return ⟨_,FirstPath.prior h.1⟩
      else none
    else none
  else none

def main (args : List String) : IO UInt32 := do
  let [file,name,expected] := args | return 2
  let b ← IO.FS.readBinFile file
  let opts := predict b name.toUTF8
  IO.println s!"resources {opts.isSome}, public-set {(FirstPath.set? b name.toUTF8).isSome}"
  if let some o := opts then
    unless (FirstPath.set? b name.toUTF8) == some o.val do return 1
  return if opts.isSome == (expected == "yes") then 0 else 1
