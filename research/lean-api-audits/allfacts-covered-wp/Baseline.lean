import CoveredRoles
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.Soname
namespace Patchelf.Research.ForceRole
private theorem each_ok {P : α → Prop} (get : (x : α) → Except String (PLift (P x)))
    (xs : List α) (ok : ∀ x ∈ xs, (get x).isOk=true) : (VersionSupport.allFacts get xs).isOk=true := by
  let rec go (rest : List α) (finish : (∀ x ∈ rest,P x) → ∀ x∈xs,P x)
      (all : ∀ x∈rest,(get x).isOk=true) : (VersionSupport.allFacts.go get xs rest finish).isOk=true := by
    cases rest with
    | nil => rfl
    | cons x tl =>
      have first := all x (by simp)
      cases h : get x with
      | error e => simp [h,Except.isOk,Except.toBool] at first
      | ok p =>
        rw [VersionSupport.allFacts.go]
        simp only [h,bind,Except.bind]
        exact go tl _ (fun y mem => all y (List.mem_cons_of_mem _ mem))
  exact go xs id ok

theorem coveredRows_admits (h : Covered src xs ys old fresh rows text)
    (oldEq : poolCells src xs old=p) : (coveredRows src text p xs ys old fresh rows oldEq).isOk=true := by
  let get := fun r => rowCheck src text p xs ys old fresh r oldEq
  have all := each_ok get rows.toList (fun r m => rowCheck_admits oldEq (h r (by simpa using m)))
  cases res : VersionSupport.allFacts get rows.toList with
  | error e => simp [res,Except.isOk,Except.toBool] at all
  | ok p =>
    dsimp only [get] at res
    unfold coveredRows
    rw [res]
    rfl

theorem fromPools_admits (h : Covered src xs ys old fresh a text)
    (bounds : old.pos+old.len≤src.size ∧ fresh.pos+fresh.len≤src.size)
    (rows : b=a.map toRpath ∧ (a.filter (fun r => pathTag r.1)).size=1 ∧ text.isEmpty=false)
    (vx : Licensed src xs []) (vy : Licensed src ys [])
    (before : old.bytes (emit src xs)=p) (after : fresh.bytes (emit src ys)=q)
    (hx : pathRoleStrings p a=.ok x) (hy : pathRoleStrings q b=.ok y) :
    (fromPools src text xs ys vx vy old fresh a b x y p q before after hx hy).isOk=true := by
  obtain ⟨lo,hi⟩ := bounds
  obtain ⟨mapped,one,nonempty⟩ := rows
  let eq := (poolCells_emitted vx lo).symm.trans before
  have success := coveredRows_admits h eq
  cases z : coveredRows src text p xs ys old fresh a eq with
  | error e => simp [z,Except.isOk,Except.toBool] at success
  | ok w =>
    unfold fromPools
    simp only [demand,dif_pos (And.intro lo hi), bind, Except.bind, pure, Except.pure]
    rw [z]
    simp only [dif_pos (And.intro mapped (And.intro one nonempty))]
    rfl
end Patchelf.Research.ForceRole
#print axioms Patchelf.Research.ForceRole.fromPools_admits
