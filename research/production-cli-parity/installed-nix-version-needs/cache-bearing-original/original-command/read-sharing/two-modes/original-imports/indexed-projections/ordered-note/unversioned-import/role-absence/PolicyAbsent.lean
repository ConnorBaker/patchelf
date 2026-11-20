import NoVersionRoles
open Patchelf.Elf ClassView MappedPathSet
namespace AbsentVersym
abbrev Absent (s : PathNameSource) (tag : Nat) := ∀ w ∈ s.worlds, ∀ r ∈ w.2,
  r.rows.any (·.1 == tag) = false
abbrev Empty (s : PathNameSource) := ∀ w ∈ s.worlds, ∀ r ∈ w.2, r.uses.isEmpty = true

def policyCell (r : PathNameRole) (x : Nat × Nat) : Option (Nat × Nat) :=
  if [5,10].contains x.1 || r.strings.any (fun s => s.1 == x.1) then none
  else some (x.1, if [3,4,6,7,12,13,17,23,25,26,32,34,36,
    0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains x.1 then 0 else x.2)

private theorem roleAbsent (g : Good r) (notString : pathStringTag k = false)
    (numeric : [5,10].contains k = false) :
    (r.rows.filterMap (policyCell r)).any (·.1 == k) = false ↔
    r.rows.any (·.1 == k) = false := by
  have no : r.strings.any (·.1 == k) = false := by
    apply Array.any_eq_false'.mpr; intro x hx
    simpa only [beq_iff_eq] using
      (show x.1 ≠ k from fun eq => by simpa [eq,notString] using g.2 x hx)
  simp only [Array.any_eq_false',Array.forall_mem_filterMap,beq_iff_eq]
  constructor
  · intro h x hx eq
    have kept := h x hx
    simp [policyCell,eq,no] at kept
    simp at numeric
    omega
  · intro h x hx y hy eq
    unfold policyCell at hy
    split at hy <;> try contradiction
    cases hy
    exact h x hx eq

def policyAbsent (z : List (Nat × List (Array (Nat × Nat)))) (k : Nat) :=
  ∀ w ∈ z, ∀ rows ∈ w.2, rows.any (·.1 == k) = false

theorem policyIff (good : All s) (notString : pathStringTag k = false)
    (numeric : [5,10].contains k = false) :
    policyAbsent (policies s).2 k ↔ Absent s k := by
  change (∀ w ∈ s.worlds.map (fun w => (w.1,w.2.map (fun r => r.rows.filterMap (policyCell r)))),
    ∀ rs ∈ w.2, rs.any (·.1 == k) = false) ↔ _
  simp only [List.forall_mem_map]
  exact forall_congr' fun w => forall_congr' fun hw => forall_congr' fun r =>
    forall_congr' fun hr => roleAbsent (good w hw r hr) notString numeric

theorem transfer {src dst : ByteArray} (old : pathNameSource src = .ok (some s))
    (new : pathNameSource dst = .ok (some t)) (policy : policies t = policies s)
    (ns : pathStringTag k = false) (num : [5,10].contains k = false)
    (absent : Absent s k) : Absent t k := by
  apply (policyIff (elected dst _ new _ rfl) ns num).mp
  rw [policy]
  exact (policyIff (elected src _ old _ rfl) ns num).mpr absent

theorem emptyOf (read : pathNameSource src = .ok (some s)) (absent : Absent s 0x6ffffff0) :
    Empty s := by
  intro w hw r hr
  rw [((elected src _ read _ rfl) w hw r hr).1 (absent w hw r hr)]
  rfl

theorem both {src dst : ByteArray} (old : pathNameSource src = .ok (some s))
    (new : pathNameSource dst = .ok (some t)) (policy : policies t = policies s)
    (absent : Absent s 0x6ffffff0) : Empty s ∧ Empty t :=
  ⟨emptyOf old absent, emptyOf new (transfer old new policy (by decide) (by decide) absent)⟩
end AbsentVersym
#print axioms AbsentVersym.both
