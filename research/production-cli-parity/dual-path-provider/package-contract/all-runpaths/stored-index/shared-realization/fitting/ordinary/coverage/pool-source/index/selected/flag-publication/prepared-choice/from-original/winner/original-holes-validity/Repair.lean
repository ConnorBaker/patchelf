import Patchelf.CLI.PathOccurrences
open Patchelf Elf ClassView CLI PathOccurrences
namespace WinningValidity
attribute [local irreducible] PathVersionPlacement.layout pathNameSource PathVersionPlacement.plan PathVersionPlacement.writeAt StoredNeeded.Licensed
private theorem bindOK {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

private theorem loopClosed {P : ByteArray → Prop} (r : Std.Legacy.Range) (step : Nat → Except String ByteArray)
    (closed : ∀ i x, step i = .ok x → P x) (finish : MProd (Option ByteArray) PUnit)
    (h : (forIn r ⟨none,⟨⟩⟩ fun i _ => match step i with
      | .ok x => pure (.done ⟨some x,⟨⟩⟩)
      | _ => do pure PUnit.unit; pure (.yield ⟨none,⟨⟩⟩) : Except String _) = .ok finish) :
    ∀ x, finish.fst = some x → P x := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' r.start r.size r.step = xs at h
  induction xs with
  | nil => cases h; simp
  | cons i _ ih =>
    rw [List.forIn_cons] at h
    cases e : step i with
    | ok y =>
      simp only [e, pure_bind] at h
      cases h
      intro x hx
      cases hx
      exact closed i y e
    | error => simp only [e,pure_bind] at h; exact ih h

theorem repairReturns {accept : ByteArray → Except String ByteArray} {P : ByteArray → Prop}
    (closed : ∀ input result, accept input = .ok result → P result)
    (h : PathVersionPlacement.repair src s out accept clear = .ok result) : P result := by
  unfold PathVersionPlacement.repair at h
  obtain ⟨b,_,h⟩ := bindOK h
  obtain ⟨_ | target,_,h⟩ := bindOK h
  · cases h
  obtain ⟨a,_,h⟩ := bindOK h
  obtain ⟨_,_,h⟩ := bindOK h
  let trial := fun tail => do
    let (words,reads) ← PathVersionPlacement.plan src s b b.loaded tail
    if _ : StoredNeeded.Licensed src words reads then
      PathVersionPlacement.writeAt out target a b.loaded tail >>= accept
    else throw "version placement conflicts with original read"
  have tryClosed (n y) (g : trial n = .ok y) : P y := by
    obtain ⟨⟨words,reads⟩,_,g⟩ := bindOK g
    dsimp only at g
    split at g
    · obtain ⟨input,_,ok⟩ := bindOK g
      exact closed input _ ok
    · cases g
  dsimp only at h
  split at h
  · cases h
    exact tryClosed _ _ ‹_›
  · change (if _ then _ else _) = Except.ok result at h
    split at h
    · split at h
      · obtain ⟨r,g,h⟩ := bindOK h
        cases eq : r.fst with
        | none => rw [eq] at h; cases h
        | some x =>
          rw [eq] at h
          cases h
          exact loopClosed _ (fun i => trial (some ((b.align - (b.dyn.addr+b.stop)%b.align)%b.align + i * b.align))) (fun i => tryClosed _) r g _ eq
      · cases h
    · cases h
