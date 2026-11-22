import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView MappedPathSet
namespace TypedPlaced

private def scalar (needs : Bool) (k : Nat) :=
  decide (k≤37) || [0x6ffffef5,0x6ffffff9,0x6ffffffa,0x6ffffffb].contains k ||
  (needs && [0x6ffffffe,0x6fffffff,0x6ffffff0].contains k)

private def keep (r : PathNameRole) := r.rows.filterMap fun (k,v) =>
  if [5,10].contains k || r.strings.any (fun x => x.1==k) then none
  else some (k,if [3,4,6,7,12,13,17,23,25,26,32,34,36,
    0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains k then 0 else v)

private theorem role (r : PathNameRole) (b : Bool) :
    r.rows.all (fun x => scalar b x.1 || r.strings.any (fun t => t.1==x.1)) =
    (keep r).all (fun x => scalar b x.1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Array.all_eq_true_iff_forall_mem,keep]
  constructor
  · intro h row mem
    obtain ⟨⟨k,v⟩,old,found⟩ := Array.mem_filterMap.mp mem
    dsimp only at found
    split at found
    · cases found
    · next cleared =>
      cases found
      have key := h (k,v) old
      simp_all
  · intro h row mem
    obtain ⟨k,v⟩ := row
    by_cases small : [5,10].contains k = true
    · simp at small
      rcases small with rfl|rfl <;> rfl
    · by_cases ref : (r.strings.any fun t => t.1==k)=true
      · simp [ref]
      · have kept : (k,(if [3,4,6,7,12,13,17,23,25,26,32,34,36,0x6ffffef5,0x6ffffff0,0x6ffffffc,0x6ffffffe].contains k then 0 else v)) ∈ keep r := by
          apply Array.mem_filterMap.mpr
          exact ⟨(k,v),mem,by simp_all⟩
        have admitted := h _ kept
        simp only [admitted,Bool.true_or]

private def allowed (b : Bool) (p : Array (Array (Nat×Nat)) × List (Nat × List (Array (Nat×Nat)))) :=
  p.1.all (fun a => a.all fun x => scalar b x.1) &&
    p.2.all (fun (_,xs) => xs.all (fun a => a.all fun x => scalar b x.1))

theorem support_is_policy (s : PathNameSource) (b : Bool) :
    supported s b = allowed b (policies s) := by
  change (s.linked.all (fun r => r.rows.all (fun x => scalar b x.1 || r.strings.any (fun t => t.1==x.1))) &&
    s.worlds.all (fun w => w.2.all (fun r => r.rows.all (fun x => scalar b x.1 || r.strings.any (fun t => t.1==x.1))))) =
    allowed b (s.linked.map keep,s.worlds.map fun w => (w.1,w.2.map keep))
  simp only [allowed,Array.all_map,List.all_map,Function.comp_def,role]

theorem support_of_policy (a z : PathNameSource) (eq : policies z=policies a) (b : Bool) :
    supported z b=supported a b := by rw [support_is_policy,support_is_policy,eq]
end TypedPlaced
