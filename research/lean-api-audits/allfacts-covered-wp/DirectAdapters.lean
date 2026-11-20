import CoveredRoles
import Direct
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Research.Soname Patchelf.Research.ForceRole
namespace AllFactsTrial
theorem covered_direct (h : Covered src xs ys old fresh rows text)
    (oldEq : poolCells src xs old=p) : (coveredRows src text p xs ys old fresh rows oldEq).isOk=true := by
  let get := fun r => rowCheck src text p xs ys old fresh r oldEq
  have all := AllFactsTrial.each_ok get rows.toList (fun r m => rowCheck_admits oldEq (h r (by simpa using m)))
  cases res : VersionSupport.allFacts get rows.toList <;>
    simp_all [coveredRows,get,Except.isOk,Except.toBool,bind,Except.bind,pure,Except.pure]

theorem pools_direct (h : Covered src xs ys old fresh a text)
    (bounds : old.pos+old.len≤src.size ∧ fresh.pos+fresh.len≤src.size)
    (rows : b=a.map toRpath ∧ (a.filter (fun r => pathTag r.1)).size=1 ∧ text.isEmpty=false)
    (vx : Licensed src xs []) (vy : Licensed src ys [])
    (before : old.bytes (emit src xs)=p) (after : fresh.bytes (emit src ys)=q)
    (hx : pathRoleStrings p a=.ok x) (hy : pathRoleStrings q b=.ok y) :
    (fromPools src text xs ys vx vy old fresh a b x y p q before after hx hy).isOk=true := by
  obtain ⟨lo,hi⟩ := bounds
  obtain ⟨mapped,one,nonempty⟩ := rows
  let eq := (poolCells_emitted vx lo).symm.trans before
  have success := covered_direct h eq
  cases z : coveredRows src text p xs ys old fresh a eq with
  | error e => simp [z,Except.isOk,Except.toBool] at success
  | ok w =>
    unfold fromPools
    simp only [demand,dif_pos (And.intro lo hi), bind, Except.bind, pure, Except.pure]
    rw [z]
    simp only [dif_pos (And.intro mapped (And.intro one nonempty))]
    rfl
end AllFactsTrial
