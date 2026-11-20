import OrderedQuery
import SysVReach

namespace Patchelf.Research.OrderedQuery
open Patchelf.Elf ClassView MappedVersym SysV

private theorem pathRecord {f read base limit head s edges} (g : Graph f read base limit)
    (active : s ≠ 0 → g.path s ≠ []) (arrives : s ≠ 0 → Reach f read base head s)
    (records : ∀ k, Reach f read base head k → Recorded f read base edges k) :
    ∀ k ∈ g.path s, Recorded f read base edges k := by
  by_cases zero : s = 0
  · simp [zero,g.nil]
  obtain ⟨w,raw,eqp,next⟩ := g.edge s (active zero)
  intro k hk
  rw [eqp,List.mem_cons] at hk
  rcases hk with eq | hk
  · exact eq ▸ records _ (arrives zero)
  · exact pathRecord g next (fun nz => .link (arrives zero) raw nz) records _ hk
termination_by (g.path s).length
decreasing_by simp [eqp]

private theorem sysvWalk_path {f read base limit edges} (g : Graph f read base limit)
    (fuel s : Nat) (active : s ≠ 0 → g.path s ≠ [])
    (records : ∀ k ∈ g.path s, Recorded f read base edges k)
    (enough : (g.path s).length ≤ fuel) : sysvWalk edges fuel s = g.path s := by
  induction fuel generalizing s with
  | zero =>
    have empty : g.path s = [] := by simpa using enough
    simp [sysvWalk,empty]
  | succ fuel ih =>
    by_cases zero : s = 0
    · simp [sysvWalk,zero,g.nil]
    obtain ⟨w,raw,eqp,next⟩ := g.edge s (active zero)
    obtain ⟨w',raw',rec⟩ := records s (by simp [eqp])
    have eq : w' = w := Except.ok.inj (raw'.symm.trans raw)
    subst w'
    rw [sysvWalk,if_neg zero,rec,eqp]
    apply congrArg (List.cons s)
    exact ih _ next (fun k hk => records k (by simp [eqp,hk])) (by simpa [eqp] using enough)

/-- The actual reader's returned edges reproduce each source chain in order, using
    the actual query's edge-array length as the fuel for every bucket. -/
theorem sysvLookup_ordered {f read addr bucketCount limit} {heads : ByteArray}
    (rh : read (addr+8) (4*bucketCount) = .ok heads)
    (g : Graph f read (addr+8+4*bucketCount) limit)
    (roots : ∀ j < bucketCount, let s := f.read heads (4*j) 4
      s ≠ 0 → g.path s ≠ []) :
    ∃ (count : Nat) (edges : Edges), sysvLookup f read addr bucketCount limit =
      .ok (count, if edges.isEmpty then .empty else .sysv heads edges) ∧
      ∀ j < bucketCount, let head := f.read heads (4*j) 4
        sysvWalk edges edges.size head = g.path head := by
  obtain ⟨n,e,run,cover⟩ := sysvLookup_reachable rh g roots
  refine ⟨n,e,run,?_⟩
  intro j hj
  let head := f.read heads (4*j) 4
  have records := pathRecord (s := head) g (roots j hj) Reach.head (fun k h => (cover j hj k h).2)
  apply sysvWalk_path g _ _ (roots j hj) records
  by_cases emp : g.path head = []
  · change (g.path head).length ≤ _
    simp [emp]
  have sub : g.path head ⊆ e.toList.map Prod.fst := by
    intro k hk
    obtain ⟨w,_,matchEdge⟩ := records k hk
    obtain ⟨a,b,h,_⟩ := List.lookup_eq_some_iff.mp matchEdge
    simp [h]
  simpa using length_le_of_nodup_subset (g.valid head emp).2 sub

/-- For the i386 reader each named query enumerates exactly the symbols along
    its selected source bucket, including the empty and shared-suffix cases. -/
theorem sysvLookup_candidates {read addr bucketCount limit} {heads : ByteArray}
    (rh : read (addr+8) (4*bucketCount) = .ok heads)
    (size : heads.size = 4*bucketCount)
    (g : Graph ⟨false,false⟩ read (addr+8+4*bucketCount) limit)
    (roots : ∀ j < bucketCount, let s := (Format.mk false false).read heads (4*j) 4
      s ≠ 0 → g.path s ≠ []) :
    ∃ count route, sysvLookup ⟨false,false⟩ read addr bucketCount limit = .ok (count,route) ∧
      ∀ name, candidates name route =
        if bucketCount = 0 then [] else
          let j := (sysvHash name).toNat % bucketCount
          g.path ((Format.mk false false).read heads (4*j) 4) := by
  by_cases zero : bucketCount = 0
  · subst bucketCount
    refine ⟨0,.empty,?_,by simp [candidates]⟩
    simp [sysvLookup,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
      rh,bind,Except.bind,pure,Except.pure] at *
  obtain ⟨n,e,run,walk⟩ := sysvLookup_ordered rh g roots
  refine ⟨n,_,run,?_⟩
  intro name
  rw [if_neg zero]
  let j := (sysvHash name).toNat % bucketCount
  have hj : j < bucketCount := Nat.mod_lt _ (by omega)
  have w := walk j hj
  by_cases emp : e.isEmpty = true
  · have nil : e = #[] := by simpa using emp
    subst e
    simpa [candidates,sysvWalk] using w
  · simp only [emp,Bool.false_eq_true,if_false,candidates]
    change sysvWalk e e.size ((Format.mk false false).read heads (4*((sysvHash name).toNat % (heads.size/4))) 4) = _
    simpa [size,j] using w

end Patchelf.Research.OrderedQuery
#print axioms Patchelf.Research.OrderedQuery.sysvLookup_ordered
#print axioms Patchelf.Research.OrderedQuery.sysvLookup_candidates
