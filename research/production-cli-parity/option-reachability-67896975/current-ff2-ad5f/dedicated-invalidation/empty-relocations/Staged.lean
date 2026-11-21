import Patchelf.CLI.Flags
import Row
namespace Patchelf.Elf.ClassView.EmptyRelocation
open StoredNeeded
private theorem bind_ok {x : Except String α} {k : α → Except String β}
    (h : x >>= k = .ok y) : ∃ z, x = .ok z ∧ k z = .ok y := by
  cases x with
  | error e => contradiction
  | ok z => exact ⟨z,rfl,h⟩

private theorem need_ok {b : Bool} {msg : String} {u : Unit} (h : need b msg = .ok u) : b = true := by
  cases b <;> first | rfl | contradiction

theorem published {src stage out : ByteArray} {alt : Unit → Except String ByteArray}
    {v : View} {p : {plan : CacheErasure // Licensed src plan.words plan.reads}} {j : Nat}
    (active : (linuxMips32 src && src != stage && !((noRuntimeCache src.size).run src).isOk) = true)
    (success : Patchelf.CLI.cacheRemovalPublication src stage alt true = .ok out)
    (seen : view src = .ok v) (planned : cacheErasure src = .ok p)
    (qualified : (qualify src v p.val j).isOk = true) : Row v.format (v.shBase j) src out := by
  obtain ⟨proof,_⟩ : ∃ h, qualify src v p.val j = .ok h := by
    cases hq : qualify src v p.val j with
    | error e => rw [hq] at qualified; contradiction
    | ok x => exact ⟨x,rfl⟩
  unfold Patchelf.CLI.cacheRemovalPublication at success
  simp only [Bool.true_and,active,↓reduceIte] at success
  obtain ⟨_,viewed,success⟩ := bind_ok success
  rw [seen] at viewed
  cases viewed
  obtain ⟨dyn,_,success⟩ := bind_ok success
  obtain ⟨_,frame,erase⟩ := bind_ok success
  have header := need_ok frame
  unfold eraseDedicatedCacheAfter at erase
  obtain ⟨_,actual,erase⟩ := bind_ok erase
  rw [planned] at actual
  cases actual
  obtain ⟨_,sized,erase⟩ := bind_ok erase
  obtain ⟨_,licensed,erase⟩ := bind_ok erase
  obtain ⟨_,_,erase⟩ := bind_ok erase
  obtain ⟨_,_,erase⟩ := bind_ok erase
  obtain ⟨_,_,erase⟩ := bind_ok erase
  obtain ⟨_,_,erase⟩ := bind_ok erase
  obtain ⟨_,_,erase⟩ := bind_ok erase
  change Except.ok (p.val.output stage) = Except.ok out at erase
  cases erase
  apply proof.down stage dyn
  · exact header
  · exact eq_of_beq ((Bool.and_eq_true_iff.mp (need_ok sized)).1)
  · exact of_decide_eq_true (need_ok licensed)
#print axioms published
end Patchelf.Elf.ClassView.EmptyRelocation
