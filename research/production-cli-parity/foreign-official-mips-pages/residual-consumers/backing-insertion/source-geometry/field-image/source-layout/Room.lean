import Patchelf.Elf.ClassPlacement

namespace Patchelf.Research.ProductionInsertion
open Elf.ClassView

private theorem checkedRange (n : Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (each : ∀ i : Fin n, f i () = .ok (.yield ())) :
    forIn [:n] () f = .ok () := by
  have loop (xs : List Nat) (inside : ∀ i ∈ xs, i < n) : forIn xs () f = .ok () := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons, each ⟨i,inside i (by simp)⟩]
      exact ih (fun j hj => inside j (by simp [hj]))
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply loop
  intro i h
  simpa [Std.Legacy.Range.size] using h

private theorem afterRange {α : Type} (n : Nat) (f : Nat → Unit → Except String (ForInStep Unit))
    (k : Unit → Except String α) (each : ∀ i : Fin n, f i () = .ok (.yield ())) :
    (forIn [:n] () f >>= k) = k () := by rw [checkedRange n f each]; rfl

abbrev metadata (v : View) := #[v.ehdr,v.pht,v.sht]
abbrev fileSections (v : View) := v.sections.filter (fun s => s.kind != 8 && s.file.len != 0)
abbrev occupied (v : View) := metadata v ++ (fileSections v).map (·.file) ++ v.segments.map (·.file)

/-- All conditions concern the source and an independently proposed extent.
    Each retained table and file-backed section must be disjoint; an unused
    zero file interval permits this writer to keep all later origins fixed. -/
def ZeroRoom (v : View) (input : ByteArray) (area : Span) : Prop :=
  (∀ i : Fin (metadata v).size,
    !(metadata v)[:i].toArray.any (·.overlaps (metadata v)[i]) &&
    !(fileSections v).any (fun s => (metadata v)[i].overlaps s.file)) ∧
  (∀ i : Fin (fileSections v).size,
    !(fileSections v)[:i].toArray.any (fun s => (fileSections v)[i].file.overlaps s.file)) ∧
  area.within input.size ∧ (occupied v).any (·.overlaps area) = false ∧ (area.bytes input).data.all (· == 0)

instance (v : View) (input : ByteArray) (area : Span) : Decidable (ZeroRoom v input area) := by
  unfold ZeroRoom; infer_instance

theorem zero_room (v : View) (source staged : ByteArray) (area : Span) (page : Nat)
    (room : ZeroRoom v source area) : makeRoom v source staged area page = .ok (0,staged) := by
  obtain ⟨headers,sections,within,clear,zero⟩ := room
  have step (b : Bool) (message : String) (yes : b = true) :
      (do need b message; pure (.yield ()) : Except String (ForInStep Unit)) = .ok (.yield ()) := by
    rw [yes]; rfl
  unfold makeRoom roomFields
  rw [afterRange]
  · rw [afterRange]
    · change (if area.within source.size && !(occupied v).any (·.overlaps area) &&
          (area.bytes source).data.all (· == 0) then _ else _) = _
      rw [within,clear,zero]
      rfl
    · intro i
      rw [Array.getElem?_eq_getElem i.isLt]
      exact step _ _ (sections i)
  · intro i
    rw [Array.getElem?_eq_getElem i.isLt]
    exact step _ _ (headers i)

end Patchelf.Research.ProductionInsertion
