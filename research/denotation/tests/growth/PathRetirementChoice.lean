import ElfTheory.FirstPath
import Batteries.Tactic.OpenPrivate

open ElfTheory
open private qualify? action_of_changes from ElfTheory.Addition
namespace PathRetirementChoice
open Addition
private def previous (src : ByteArray) (rs : List ByteArray) (s : Selection) :=
  [.inPlace,.relocated,.fitting].findSome? fun how => (input? src rs how s).bind qualify?
theorem sameAvailable (src : ByteArray) (rs : List ByteArray) (s : Selection) :
    (prepare? src rs s).isSome ↔ (previous src rs s).isSome := by
  simp only [prepare?,previous,List.findSome?_isSome_iff]
  constructor <;> rintro ⟨how,_,h⟩ <;> exact ⟨how,by cases how <;> simp,h⟩
theorem sameFallback (src : ByteArray) (rs : List ByteArray) (s : Selection)
    (miss : (input? src rs .fitting s).bind qualify? = none) : prepare? src rs s = previous src rs s := by
  simp [prepare?,previous,List.findSome?,miss]
theorem sameOther (src : ByteArray) (rs : List ByteArray) (s : Selection) (h : s.isPath = false) :
    prepare? src rs s = previous src rs s := by
  apply sameFallback
  have miss : input? src rs .fitting s = none := by cases s <;> first | rfl | simp [Selection.isPath] at h
  simp [miss]
/-- The qualified opposite-mode slot determines the public file from the old bytes,
    its projected input, and the same support conditions used by Addition.Source. -/
theorem fitting_from (src name : ByteArray) (force : Bool)
    {i : Input src [name] (pathSelection force)} {spans extra : List Editor.Header.Area}
    (orig : Removal.Original src) (absent : NeededRead.values orig.rows (pathSelection force).tag = [])
    (phase : changesPath? src name force = some true)
    (binding : input? src [name] .fitting (pathSelection force) = some i)
    (seen : i.protection? = some spans)
    (frame : (∀ a ∈ spans, a.stop ≤ src.size) ∧ Editor.Header.preserves src spans i.writes)
    (support : i.bound.support? i.after i.raw (!(pathSelection force).isPath) = some extra)
    (room : Removal.licensed i.bound i.raw extra) :
    FirstPath.set? src name force = some (Editor.Header.emit src i.writes) := by
  have q : ∃ p, (input? src [name] .fitting (pathSelection force)).bind qualify? = some p ∧ p.input = i := by
    simp [binding,qualify?,seen,frame,Removal.Original.place?,support,room,Option.attach]
    exact ⟨_,⟨frame.1,rfl⟩,rfl⟩
  obtain ⟨p,selected,rfl⟩ := q
  have miss : direct? src name force = none := by
    have slot : PathFitting.acquire? src orig (pathSelection force).tag name = none := by
      cases force <;> simp only [pathSelection,Selection.tag] at absent ⊢ <;>
        simp [PathFitting.acquire?,absent]
    simp [direct?,orig.selected,slot,Option.attach]
  obtain ⟨_,action⟩ := action_of_changes phase
  apply FirstPath.prior
  simp [setPath?,action,writePath?,pathSchedule?,prepare?,List.findSome?,miss,selected]
end PathRetirementChoice

open PathRetirementChoice Addition Editor.Header in
def main (args : List String) : IO Unit := do
  let [input,name,expected] := args | throw (IO.userError "expected original, new forced path and emitted file")
  let src ← IO.FS.readBinFile input
  let target := name.toUTF8
  let computed := Id.run do
    let some orig := Removal.original? src | return none
    let some ⟨i,binding⟩ := (input? src [target] .fitting (pathSelection true)).attach | return none
    let some ⟨spans,seen⟩ := i.protection?.attach | return none
    let some ⟨extra,support⟩ := (i.bound.support? i.after i.raw (!(pathSelection true).isPath)).attach | return none
    if h : NeededRead.values orig.rows 15 = [] ∧ changesPath? src target true = some true ∧
        ((∀ a ∈ spans, a.stop ≤ src.size) ∧ preserves src spans i.writes) ∧ Removal.licensed i.bound i.raw extra then
      have _ := fitting_from src target true orig h.1 h.2.1 binding seen h.2.2.1 support h.2.2.2
      return some (emit src i.writes)
    return none
  unless computed == some (← IO.FS.readBinFile expected) do throw (IO.userError "fitting resources or expected bytes differ")
