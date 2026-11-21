import WindowCache
open Patchelf Elf ClassView StoredNeeded I386Image
namespace I386Image

abbrev finishKind (s : Segment) :=
  s.kind != 0 && s.kind != 1 && s.kind != 2 && s.kind != 3 && s.kind != 6 && s.kind != 0x6474e552

/-- Literal statements from finishDynamicString, with its original index order.
    A missing row or a changed visible slice preserves the caller's diagnostic. -/
def finishSegments (before checked : View) (src target : ByteArray) (next : Except String α) : Except String α := do
  for i in [:before.segments.size] do
    let some old := before.segments[i]? | throw "source segment"
    if finishKind old then
      let some new := checked.segments[i]? | throw "target segment"
      need (old.file.bytes src == new.file.bytes target) "retained segment bytes differ"
  next

def Model.SegmentFrame (p : Model) (v : View) (src : ByteArray) : Prop :=
  ∀ i : Fin v.segments.size, finishKind v.segments[i]=true →
    ∃ s, p.v.segments[i.val]?=some s ∧ s.file.len=v.segments[i].file.len ∧
      s.file.bytes p.out=v.segments[i].file.bytes src

private def ready (p : Model) (src : ByteArray) (old : Segment) : Option Segment → Prop
  | none => False
  | some s => s.file.len=old.file.len ∧
    (s.file.len=0 ∨ (p.Aperture s.file ∧ p.window s.file=old.file.bytes src))
private instance (p src old s) : Decidable (ready p src old s) := by
  cases s <;> unfold ready <;> infer_instance

def Model.segmentFrame (p : Model) (frame : p.Frame) (v : View) (src : ByteArray) :
    Except String (PLift (p.SegmentFrame v src)) := do
  let ⟨rows⟩ ← demand (∀ i : Fin v.segments.size, finishKind v.segments[i]=true →
    ready p src v.segments[i] (p.v.segments[i.val]?))
    "retained segment source window differs"
  return ⟨by
    intro i hi
    have r := rows i hi
    cases e : p.v.segments[i.val]? with
    | none => simp [e,ready] at r
    | some s =>
      simp only [e,ready] at r
      refine ⟨s,rfl,r.1,?_⟩
      rcases r.2 with empty | obs
      · have z := r.1.symm.trans empty
        change v.segments[i.val].file.len=0 at z
        simp [Span.bytes,empty,z]
      · exact (Model.window_eq frame obs.1).trans obs.2⟩

private theorem forAll (xs : List Nat) (step : Nat → Unit → Except String (ForInStep Unit))
    (ok : ∀ i ∈ xs, step i () = .ok (.yield ())) : forIn xs () step=.ok () := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    rw [List.forIn_cons,ok a (by simp)]
    exact ih (fun i h => ok i (by simp [h]))

theorem Model.finishSegments_ok (p : Model) (v : View) (src : ByteArray) (f : p.SegmentFrame v src) (next : Except String α) :
    finishSegments v p.v src p.out next=next := by
  letI : LawfulBEq ByteArray := byteArrayLawfulBEq
  unfold finishSegments
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one,← List.range_eq_range']
  rw [forAll]
  · rfl
  intro i hi
  have valid := List.mem_range.mp hi
  rw [getElem?_pos v.segments i valid]
  by_cases k : finishKind v.segments[i]=true
  · obtain ⟨s,atI,_,eq⟩ := f ⟨i,valid⟩ k
    change s.file.bytes p.out=v.segments[i].file.bytes src at eq
    simp only [k,ite_true,atI,eq,beq_self_eq_true,need,pure_bind]
    rfl
  · simp [k]; rfl
end I386Image
#print axioms I386Image.Model.finishSegments_ok
