import Binder
open Editor Header Dynamic
namespace OriginalHeader
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem allocator {src head tableArea ps} (read : table src head true = .ok (tableArea,ps))
    (payload : ByteArray) (ss : Array Entry) (metadata : List Area) (support : MemorySupport)
    (spans : List Area) (alignment : Nat) (pageSize newHeader : Option Nat) :
    Covers (historical src payload ps ss metadata support spans alignment pageSize newHeader)
      (freshPlace src payload ps ss metadata support spans alignment pageSize newHeader) := by
  rw [oldBinder,newBinder]
  cases orig : (ps.toList.filter (·.kind == 1)).head? with
  | none => simp only [withStep,orig]; exact same _
  | some first =>
    cases row : ps[0]? with
    | none => simp only [withStep,orig,row]; exact same _
    | some initial =>
      have positive : 0 < ps.size := by
        by_cases yes : 0 < ps.size
        · exact yes
        · rw [Array.getElem?_eq_none (by omega : ps.size ≤ 0)] at row
          contradiction
      cases pg : pageSizes.reverse.find? (compatible ps) with
      | none =>
        simp only [withStep,orig,row,pg]
        exact same _
      | some page =>
        simp only [withStep,orig,row,pg]
        apply before; intro _ _
        apply before; intro _ _
        apply before; intro _ _
        apply before; intro _ _
        apply after
        simp only [List.forIn_cons,List.forIn_nil]
        simp only [bind_assoc,pure_bind]
        have h₁ : 0 < (format src).headerSize := by
          simp [Format.headerSize,Format.pick]; split <;> decide
        have h₂ : 0 < (format src).stride true := by
          simp [Format.stride,Format.pick]; split <;> decide
        have one := step (base := first.va) (a := ⟨0,(format src).headerSize⟩) read pg h₁
        have two := step (base := first.va) (a := ⟨initial.base,ps.size*(format src).stride true⟩) read pg
          (Nat.mul_pos positive h₂)
        cases h : stepOld ps first.va page ⟨0,(format src).headerSize⟩ with
        | error err => intro out bad; contradiction
        | ok u => rw [one u h]; apply after two
end OriginalHeader
#print axioms OriginalHeader.allocator
