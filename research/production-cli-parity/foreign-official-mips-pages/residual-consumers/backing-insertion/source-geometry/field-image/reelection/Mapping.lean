import Linked
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

private theorem range_congr {m : Type → Type} [Monad m] {β : Type} (n : Nat) (x : β)
    (f g : Nat → β → m (ForInStep β)) (step : ∀ i < n, ∀ b, f i b = g i b) :
    forIn [:n] x f = forIn [:n] x g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_congr _ _ _ _ (fun i hi => step i (by simpa [Std.Legacy.Range.size] using hi))

private def contribution (owner : Nat) (span : Span) (i : Nat) (acc : Array Span) :
    Except String (ForInStep (Array Span)) :=
  .ok (.yield (if i = owner then acc.push span else acc))

private theorem gather (xs : List Nat) (owner : Nat) (span : Span) (acc : Array Span) :
    forIn xs acc (contribution owner span) =
    .ok (acc ++ (List.replicate (xs.count owner) span).toArray) := by
  induction xs generalizing acc with
  | nil => simp; rfl
  | cons i xs ih =>
    rw [List.forIn_cons]
    change forIn xs (if i = owner then acc.push span else acc) (contribution owner span) = _
    rw [ih]
    by_cases h : i = owner
    · subst i
      apply congrArg Except.ok
      apply Array.toList_inj.mp
      simp [List.replicate_succ,List.append_assoc]
    · simp [h]

/-- One declared load fully file-backs the election; the other loads are
    nominally separate. Geometry describes values, without calling backing. -/
structure SoleMapping (rows : Nat → Slot → Nat) (count fileSize va : Nat) (span : Span) (id : Fin count) : Prop where
  nonempty : 0 < span.len
  inside : span.within fileSize
  kind : rows id .kind = 1
  starts : rows id .address ≤ va
  ends : va + span.len ≤ rows id .address + min (rows id .fileSize) (rows id .memorySize)
  origin : rows id .offset + va - rows id .address = span.pos
  others : ∀ i : Fin count, i ≠ id → rows i .kind ≠ 1 ∨
    rows i .address + rows i .memorySize ≤ va ∨ va + span.len ≤ rows i .address

theorem selected_mapping (v : View) (b : ByteArray) (va : Nat) (span : Span) (id : Fin v.segments.size)
    (h : SoleMapping (fun i => v.format.field b v.format.program (v.phBase i)) v.segments.size b.size va span id) :
    v.backing b va span.len = .ok span := by
  let r := fun i => v.format.field b v.format.program (v.phBase i)
  have end_ : va + span.len ≤ r id .address + min (r id .fileSize) (r id .memorySize) := h.ends
  have covered : (decide (va ≥ r id .address) &&
      decide (va+span.len ≤ r id .address + min (r id .fileSize) (r id .memorySize))) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.starts,decide_eq_true end_⟩
  have elected : r id .offset + va - r id .address = span.pos := h.origin
  have ownerKind : r id .kind = 1 := h.kind
  have uniq (f : Nat → Array Span → Except String (ForInStep (Array Span)))
      (step : ∀ i < v.segments.size, ∀ a, f i a = contribution id span i a) :
      forIn [:v.segments.size] #[] f = .ok #[span] := by
    rw [range_congr _ _ _ _ step,Std.Legacy.Range.forIn_eq_forIn_range',gather]
    simp [Std.Legacy.Range.size,id.isLt]
  unfold View.backing View.backingWith
  dsimp only
  rw [uniq]
  · rfl
  · intro i hi a
    by_cases eq : i = id.val
    · subst i
      simp only [r] at covered elected ownerKind
      simp only [ownerKind,covered,elected,h.inside,contribution,
        show ((1 : Nat) != 1) = false by decide,Bool.false_eq_true,if_false,ite_true,pure_bind]
      split <;> rfl
    · have diff : (⟨i,hi⟩ : Fin _) ≠ id := by intro e; exact eq (congrArg Fin.val e)
      rcases h.others ⟨i,hi⟩ diff with no | space
      · change r i .kind ≠ 1 at no
        simp [contribution,eq,show v.format.field b v.format.program (v.phBase i) .kind ≠ 1 from no]; rfl
      · have notCovered : ¬(va ≥ r i .address ∧ va+span.len ≤ r i .address + min (r i .fileSize) (r i .memorySize)) := by
          have positive := h.nonempty
          change r i .address + r i .memorySize ≤ va ∨ va + span.len ≤ r i .address at space
          omega
        have noOverlap : (Span.mk va span.len).overlaps ⟨r i .address,r i .memorySize⟩ = false := by
          change r i .address + r i .memorySize ≤ va ∨ va + span.len ≤ r i .address at space
          simp [Span.overlaps]; omega
        change ((if _ then _ else _) : Except String _) = _
        split
        · simp [contribution,eq]; rfl
        · have uncovered : (decide (va ≥ r i .address) &&
              decide (va+span.len ≤ r i .address + min (r i .fileSize) (r i .memorySize))) = false := by
              simp only [Bool.and_eq_false_iff,decide_eq_false_iff_not]; omega
          simp only [r] at noOverlap uncovered
          simp only [noOverlap,uncovered,Bool.false_eq_true,if_false,contribution,eq,pure_bind]
          rfl

end Fields.Columns
