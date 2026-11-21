import Tables
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView Fields Columns StoredNeeded
namespace Fields.VersionGrowth

abbrev Predicted (p : PlacementImage) (read : ByteArray → Except String α) :=
  {a // ∀ out, p.emit=.ok out → read out=.ok a}

def many (p : PlacementImage) (read : ByteArray → α → Except String β)
    (one : (a : α) → Except String (Predicted p (fun out => read out a))) :
    (xs : List α) → Except String (Predicted p (fun out => xs.mapM (read out)))
  | [] => .ok ⟨[],fun _ _ => rfl⟩
  | a::as => do
    let ⟨b,head⟩ ← one a
    let ⟨bs,tail⟩ ← many p read one as
    return ⟨b::bs,fun out em => by simp only [List.mapM_cons,head out em,tail out em]; rfl⟩

def word (f : Format) (out : ByteArray) (area : Span) (st : StringTable) (w : Span) :
    Except String PathVersionNeeds.Demand := do
  let some name := st.lookup (f.read out w.pos w.len) | throw "invalid section VERNEED provider"
  let (req,_) ← (requirementAt f area ⟨true,w,st,st⟩).run out
  return PathVersionNeeds.demand name (unindexed req)

private abbrev Indexed := ClassView.Section × Nat
def atSection (v : View) (out : ByteArray) (x : Indexed) :
    Except String (Option (List PathVersionNeeds.Demand)) := do
  let (s,i) := x
  if s.kind != 0x6ffffffe then return none
  let some pool := v.sections[s.link]? | throw "missing section VERNEED pool"
  need (s.file.within out.size && pool.kind == 3 && pool.file.within out.size) "invalid section VERNEED extent or pool"
  let count := v.format.field out v.format.sectionTable (v.shBase i) .info
  need (count ≤ s.file.len/16) "section VERNEED count exceeds extent"
  let (ws,_) ← (versions v.format s.file s.file.pos count).run out
  return some (← ws.mapM (word v.format out s.file ⟨pool.file.bytes out⟩))

theorem reader (out : ByteArray) (v : View) :
    PathVersionNeeds.sections out v = v.sections.zipIdx.toList.filterMapM (atSection v out) := by
  simp only [PathVersionNeeds.sections,PathVersionNeeds.sectionsWith,Array.toList_filterMapM]
  rfl

theorem filterValues {f : α → Except String (Option β)} {xs : List α} :
    xs.mapM f=.ok opts → xs.filterMapM f=.ok (opts.filterMap id) := by
  induction xs generalizing opts with
  | nil => intro h; cases h; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,List.filterMapM_cons]
    cases e : f a with
    | error err => simp [bind,Except.bind]
    | ok b =>
      cases et : xs.mapM f with
      | error err => simp [bind,Except.bind]
      | ok bs =>
        intro h; cases h
        cases b <;> simp [bind,Except.bind,ih et,pure,Except.pure]

end Fields.VersionGrowth
