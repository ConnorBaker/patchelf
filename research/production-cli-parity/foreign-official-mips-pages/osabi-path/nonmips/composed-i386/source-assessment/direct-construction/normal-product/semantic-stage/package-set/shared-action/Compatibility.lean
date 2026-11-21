import RoleEquations
open Patchelf Elf ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem roleMapPairs (old fresh : List α) (f g : α → β) :
    fresh.map f = old.map g ↔ old.length = fresh.length ∧ ∀ p ∈ old.zip fresh, f p.2 = g p.1 := by
  induction old generalizing fresh with
  | nil => cases fresh <;> simp
  | cons a old ih => cases fresh with
    | nil => simp
    | cons b fresh => simp [ih,and_left_comm]

def oldCheck (before after : List (Array (Nat × ByteArray)))
    (requested : Option (Nat × ByteArray)) (names : List (ByteArray × ByteArray)) : Except String Unit := do
  let kept := fun (rows : Array (Nat × ByteArray)) => rows.filter (fun (k,_) => !pathTag k)
  let paths := fun (rows : Array (Nat × ByteArray)) => rows.filter (fun (k,_) => pathTag k)
  need (before.length == after.length && (before.zip after).all fun (old,new) =>
    let expected := (kept old).map fun (k,name) => (k, if k == 1 then (names.reverse.lookup name).getD name else name)
    let wanted := match requested with
      | none => #[]
      | some (tag,text) => if text.isEmpty && (paths old).isEmpty then #[]
        else #[(tag,(StringTable.findNullFrom text 0 0).getD text)]
    kept new == expected && paths new == wanted) "published dynamic strings differ from their role requests"


theorem sameChecker (old fresh : List StringRefs) (req names) :
    checkPathRoleRequest old fresh req names = oldCheck old fresh req names := by
  unfold oldCheck checkPathRoleRequest
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,roleMapEq,decide_eq_true_eq, roleMapPairs,List.all_eq_true]
  rw [←and_assoc, and_self]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rcases p with ⟨a,b⟩
  cases req with
  | none => cases names <;> simp [PathRoleValue.request]
  | some q => rcases q with ⟨tag,text⟩; cases names <;> simp [PathRoleValue.request] <;> intro _ <;> rw [observe_eq a] <;> simp only [Bool.and_eq_true]

#print axioms sameChecker
