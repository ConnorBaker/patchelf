import Published
open Patchelf.Elf ClassView StoredNeeded NeededReplacement

namespace JointIndex
/-- A changed physical field has at least one permitted original spelling, and every such
    code encodes the proposed bytes. An unchanged field keeps its literal original bytes. -/
def Offered (src : ByteArray) (opts : List Names) (f : Format) (reads : List Span)
    (s : Site) (a : Assignment) : Prop :=
  decode f s (s.word.bytes src) = .ok a.1 ∧
  if a.1 = action opts a.1 then s.word.bytes src = a.2 else
    let codes := s.codes.filter fun i =>
      decide (s.names i = some (action opts a.1).2) && permits src reads f s i
    codes ≠ [] ∧ ∀ i ∈ codes, encode f s.word.len i = a.2

private theorem offered_claim (o : Offered src opts f reads s a) : Claimed src opts f s a reads := by
  obtain ⟨read,fit⟩ := o
  refine ⟨read, ?_⟩
  unfold representation
  split <;> rename_i h
  · rw [if_pos h] at fit
    exact congrArg some fit
  · simp only [h,if_false] at fit
    unfold Site.choose
    cases found : s.codes.find? (fun i => decide (s.names i = some (action opts a.1).2) && permits src reads f s i) with
    | none => exact False.elim (fit.1 (List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp found)))
    | some i => exact congrArg some (fit.2 i (List.mem_filter.mpr
        ⟨List.mem_of_find?_eq_some found,List.find?_some (p := fun n => decide (s.names n = some (action opts a.1).2) && permits src reads f s n) found⟩))

theorem registeredOffers (r : Request) {versions : VersionRequirements} (runtime : r.hasRuntime = true)
    (seen : interpret src = .ok (owners,versions))
    (wanted : r.wanted = (owners.map (action r.options),versions))
    (acquired : (requirements src.size).run src = .ok (((f,sites),aux),ss))
    (fields : Aligned (Offered src r.options f (frame ++ ss)) sites assignments)
    (lic : Licensed src (writes sites assignments) (frame ++ ss))
    (e : ElfFile) (page : Option Nat) (reuse : Bool) :
    ∃ out, r.apply src e page reuse frame = .ok out ∧ interpret out = .ok r.wanted ∧
      ∀ span ∈ frame, span.bytes out = span.bytes src := by
  apply registered r runtime seen wanted _ e page reuse
  refine ⟨f,sites,aux,ss,assignments,acquired,?_,lic⟩
  clear acquired lic
  induction fields with
  | nil => exact .nil
  | cons o _ ih => exact .cons (offered_claim o) ih
end JointIndex
