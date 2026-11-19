import TypedTables
namespace Patchelf.Research.TypedTables
open Elf ClassView SourceStage

private instance (a b : Span) : Decidable (Apart a b) := by unfold Apart; infer_instance
private instance : DecidableEq Span := fun ⟨a,b⟩ ⟨x,y⟩ =>
  if h : a = x ∧ b = y then isTrue (by cases h.1; cases h.2; rfl)
  else isFalse (by intro e; cases e; exact h ⟨rfl,rfl⟩)
private instance (a : Assignment) (q : Span) : Decidable (compatible a q) := by
  unfold compatible; infer_instance
private instance (xs : List Assignment) (copy q : Span) (value : Option Nat) :
    Decidable (FieldRoom xs copy q value) := by unfold FieldRoom; infer_instance

/-- Executable source arithmetic for the metadata and final pool footprint. -/
def admits (v : View) (p : PathPlacement) (src payload : ByteArray) (h : ElfHeader) : Bool :=
  let xs := p.assignments v
  let copy : Span := ⟨p.off,payload.size⟩
  let rows := fun (base stride count : Nat) (small wide : List Nat) value =>
    (List.range count).all fun j =>
      [(4,small),(8,wide)].all fun (width,lanes) =>
        lanes.all fun k => decide (FieldRoom xs copy ⟨base+j*stride+k,width⟩ (value j k))
  v.format.wide && !v.format.msb && decide (p.off + payload.size ≤ src.size) &&
    (xs.all fun a => decide (Apart a.span ⟨0,64⟩)) && decide (Apart copy ⟨0,64⟩) &&
    rows h.phoff.val 56 h.phnum.toNat ph32 ph64 (phValue p) &&
    rows h.shoff.val 64 h.shnum.toNat sh32 sh64 (shValue p)

theorem of_admits (src payload : ByteArray) (v : View) (p : PathPlacement) (h : ElfHeader)
    (header : Parse.parseHeader src = .ok h) (ok : admits v p src payload h = true) :
    SourceTables v p src payload h := by
  simp only [admits,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true,
    List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at ok
  obtain ⟨⟨⟨⟨⟨⟨is64,big⟩,fit⟩,edits⟩,copy⟩,ph⟩,sh⟩ := ok
  refine ⟨?_,header,fit,edits,copy,?_,?_⟩
  · cases hf : v.format with
    | mk x y => rw [hf] at is64 big; cases x <;> cases y <;> simp_all [native]
  · intro j hj k w hw
    rcases hw with ⟨rfl,hk⟩ | ⟨rfl,hk⟩
    · exact ph j hj (4,ph32) (Or.inl rfl) k hk
    · exact ph j hj (8,ph64) (Or.inr rfl) k hk
  · intro j hj k w hw
    rcases hw with ⟨rfl,hk⟩ | ⟨rfl,hk⟩
    · exact sh j hj (4,sh32) (Or.inl rfl) k hk
    · exact sh j hj (8,sh64) (Or.inr rfl) k hk
end Patchelf.Research.TypedTables
