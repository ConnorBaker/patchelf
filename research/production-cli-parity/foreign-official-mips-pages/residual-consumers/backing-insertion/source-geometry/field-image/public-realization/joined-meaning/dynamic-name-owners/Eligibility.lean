import PublicFile
open Patchelf Elf ClassView Patchelf.Research.Growth
namespace MipsGrowthReview
def hidden : List Nat := [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]
private def accepted (k : Nat) := knownPathConsumer (DynTag.decodeU64 k.toUInt64) ||
  [0x70000001,0x70000005,0x70000006,0x7000000a,0x70000011,0x70000012,0x70000013,
   0x70000016,0x70000035].contains k
theorem excluded : hidden.all (fun k => pathStringTag k && !stringRefTag k && !accepted k) = true := by decide
private theorem peel {x : Except String α} {f : α → Except String β}
    (h : (x >>= f)=.ok b) : ∃ a, x=.ok a ∧ f a=.ok b := by
  cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

theorem ready_excludes (x : Ready src raw page) {r} (mem : r ∈ x.early.rows) : r.1 ∉ hidden := by
  intro omitted
  have e := (List.all_eq_true.mp excluded) r.1 omitted
  have off : accepted r.1=false := by simpa using (Bool.and_eq_true_iff.mp e).2
  have bad : x.early.rows.all (fun (k,_) => accepted k)=false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have yes := Array.all_eq_true_iff_forall_mem.mp all r mem
    exact Bool.noConfusion (off.symm.trans yes)
  have h := x.scrub
  unfold mipsPathSource at h
  obtain ⟨_,hd,h⟩ := peel h
  rw [x.early.hd] at hd; cases hd
  obtain ⟨_,hp,h⟩ := peel h
  rw [x.early.hp] at hp; cases hp
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,hr,h⟩ := peel h
  rw [x.early.hr] at hr; cases hr
  obtain ⟨_,_,h⟩ := peel h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,gate,_⟩ := peel h
  have needTrue {b : Bool} {msg : String} {u : Unit} (h : need b msg=.ok u) : b=true := by
    cases b <;> first | rfl | contradiction
  have passed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (needTrue gate)).1).1
  have yes : x.early.rows.all (fun (k,_) => accepted k)=true := (Bool.and_eq_true_iff.mp passed).2
  exact Bool.noConfusion (bad.symm.trans yes)
end MipsGrowthReview
#print axioms MipsGrowthReview.ready_excludes
