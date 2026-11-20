import Patchelf.Elf.MappedVersym
import Std.Data.HashMap.Lemmas
namespace Patchelf.Elf.MappedVersym.SysV
open ClassView StoredNeeded

/-- A source description of the finite paths from selected nonzero symbols.
    No chain read is required outside the selected domain. -/
structure Graph (f : Format) (read : Nat → Nat → Except String ByteArray) (base limit : Nat) where
  path : Nat → List Nat
  nil : path 0 = []
  edge : ∀ s, path s ≠ [] → ∃ w, read (base+4*s) 4 = .ok w ∧
    path s = s :: path (f.read w 0 4) ∧
    (f.read w 0 4 ≠ 0 → path (f.read w 0 4) ≠ [])
  valid : ∀ s, path s ≠ [] → s < limit ∧ (path s).Nodup

abbrev Seen := Std.HashMap Nat Nat
abbrev Cursor := MProd Nat (MProd Nat Seen)

private def step (f : Format) (read : Nat → Nat → Except String ByteArray) (base limit i : Nat)
    (_ : Nat) (st : Cursor) : Except String (ForInStep Cursor) := do
  let ⟨count,s,m⟩ := st
  if s == 0 then return .done ⟨count,s,m⟩
  need (s < limit) "invalid SysV hash chain ordinal"
  if let some prior := m[s]? then
    need (prior != i) "cyclic mapped SysV hash chain"
    return .done ⟨count,s,m⟩
  let w ← read (base+4*s) 4
  return .yield ⟨max count (s+1), f.read w 0 4, m.insert s i⟩

private def Covered (path : Nat → List Nat) (s count : Nat) := ∀ k ∈ path s, k < count

private theorem walk {f read base limit} (g : Graph f read base limit)
    (i : Nat) (fuel : List Nat) (s count : Nat) (m : Seen)
    (active : s ≠ 0 → g.path s ≠ [])
    (enough : (g.path s).length < fuel.length)
    (fresh : ∀ k ∈ g.path s, m[k]? ≠ some i)
    (past : ∀ k j, m[k]? = some j → j ≠ i → Covered g.path k count) :
    ∃ (c z : Nat) (out : Seen),
      forIn fuel (MProd.mk count (MProd.mk s m)) (step f read base limit i) = .ok ⟨c,z,out⟩ ∧
      count ≤ c ∧ Covered g.path s c ∧ ∀ k j, out[k]? = some j →
        m[k]? = some j ∨ (j = i ∧ Covered g.path k c) := by
  induction fuel generalizing s count m with
  | nil => simp at enough
  | cons x xs ih =>
    by_cases zero : s = 0
    · subst s
      exact ⟨count,0,m,by simp [List.forIn_cons,step,bind,Except.bind,pure,Except.pure],
        Nat.le_refl _,by simp [Covered,g.nil],fun k j h => Or.inl h⟩
    have nonempty := active zero
    obtain ⟨w,rd,eqp,next⟩ := g.edge s nonempty
    obtain ⟨lt,nd⟩ := g.valid s nonempty
    have f₀ := fresh s (by simp [eqp])
    cases hm : m[s]? with
    | some j =>
      have ne : j ≠ i := fun e => f₀ (e ▸ hm)
      exact ⟨count,s,m,by simp [List.forIn_cons,step,zero,need,lt,hm,ne,bind,Except.bind,pure,Except.pure],
        Nat.le_refl _,past s j hm ne,fun k j h => Or.inl h⟩
    | none =>
      rw [eqp,List.nodup_cons] at nd
      have shorter : (g.path (f.read w 0 4)).length < xs.length := by simpa [eqp] using enough
      have subfresh : ∀ k ∈ g.path (f.read w 0 4), (m.insert s i)[k]? ≠ some i := by
        intro k hk
        have neq : s ≠ k := fun e => nd.1 (e ▸ hk)
        simpa [Std.HashMap.getElem?_insert,neq] using fresh k (by simp [eqp,hk])
      have subpast : ∀ k j, (m.insert s i)[k]? = some j → j ≠ i →
          Covered g.path k (max count (s+1)) := by
        intro k j h ne u hu
        by_cases e : s = k
        · subst k; simp at h; exact (ne h.symm).elim
        · simp [Std.HashMap.getElem?_insert,e] at h
          exact Nat.lt_of_lt_of_le (past k j h ne u hu) (Nat.le_max_left ..)
      obtain ⟨c,z,out,run,inc,cov,entries⟩ := ih _ _ _ next shorter subfresh subpast
      have cs : s < c := by omega
      have full : Covered g.path s c := by
        intro k hk
        rw [eqp,List.mem_cons] at hk
        exact hk.elim (fun e => e ▸ cs) (cov k)
      refine ⟨c,z,out,?_,by omega,full,?_⟩
      · simpa [List.forIn_cons,step,zero,need,lt,hm,rd,bind,Except.bind,pure,Except.pure] using run
      · intro k j h
        rcases entries k j h with inserted | covered
        · by_cases e : s = k
          · subst k; simp at inserted; exact Or.inr ⟨inserted.symm,full⟩
          · exact Or.inl (by simpa [Std.HashMap.getElem?_insert,e] using inserted)
        · exact Or.inr covered

private def bucket (f : Format) (read : Nat → Nat → Except String ByteArray)
    (base limit : Nat) (heads : ByteArray) (i : Nat) (st : MProd Nat Seen) :
    Except String (ForInStep (MProd Nat Seen)) := do
  let ⟨c,_,m⟩ ← forIn (List.range' 0 (limit+1)) ⟨st.fst,f.read heads (4*i) 4,st.snd⟩
    (step f read base limit i)
  return .yield ⟨c,m⟩

private theorem buckets {f read base limit} (g : Graph f read base limit) (heads : ByteArray)
    (n i c : Nat) (m : Seen)
    (headActive : ∀ j, i ≤ j → j < i+n → let s := f.read heads (4*j) 4
      (s ≠ 0 → g.path s ≠ []) ∧ (g.path s).length ≤ limit)
    (old : ∀ k j, m[k]? = some j → j < i ∧ Covered g.path k c) :
    ∃ (d : Nat) (out : Seen), forIn (List.range' i n) (MProd.mk c m)
      (bucket f read base limit heads) = .ok ⟨d,out⟩ ∧ c ≤ d ∧
      ∀ j, i ≤ j → j < i+n → Covered g.path (f.read heads (4*j) 4) d := by
  induction n generalizing i c m with
  | zero =>
    exact ⟨c,m,rfl,Nat.le_refl _,by omega⟩
  | succ n ih =>
    obtain ⟨active,len⟩ := headActive i (by omega) (by omega)
    obtain ⟨c₁,z,m₁,run,inc,cov,entries⟩ := walk g i (List.range' 0 (limit+1)) _ c m active
      (by simpa using Nat.lt_succ_of_le len)
      (fun k _ h => (Nat.lt_irrefl i) (old k i h).1)
      (fun k j h _ => (old k j h).2)
    obtain ⟨d,out,tail,mor,rest⟩ := ih (i+1) c₁ m₁
      (fun j hj hj' => headActive j (by omega) (by omega)) (by
        intro k j h
        rcases entries k j h with prev | ⟨rfl,hcov⟩
        · obtain ⟨early,seen⟩ := old k j prev
          exact ⟨by omega,fun u hu => Nat.lt_of_lt_of_le (seen u hu) inc⟩
        · exact ⟨by omega,hcov⟩)
    refine ⟨d,out,?_,by omega,?_⟩
    · rw [List.range'_succ,List.forIn_cons]
      simpa [bucket,run,bind,Except.bind,pure,Except.pure] using tail
    · intro j lo hi
      by_cases eq : j = i
      · subst j; exact fun k hk => Nat.lt_of_lt_of_le (cov k hk) mor
      · exact rest j (by omega) (by omega)

private theorem pathBound {f read base limit} (g : Graph f read base limit) (s : Nat) :
    ∀ k ∈ g.path s, k < limit := by
  by_cases empty : g.path s = []
  · simp [empty]
  obtain ⟨w,_,eqp,_⟩ := g.edge s empty
  intro k hk
  rw [eqp,List.mem_cons] at hk
  rcases hk with rfl | hk
  · exact (g.valid _ empty).1
  · exact pathBound g (f.read w 0 4) k hk
termination_by (g.path s).length
decreasing_by simp [eqp]

private theorem length_le_of_nodup_subset {xs ys : List Nat}
    (nd : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have hx : x ∈ ys := sub (by simp)
    have tail : xs ⊆ ys.erase x := by
      intro k hk
      have ne : k ≠ x := fun e => fresh (e ▸ hk)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hk]))
    have len := ih nd tail
    rw [List.length_erase_of_mem hx] at len
    have pos := List.length_pos_of_mem hx
    simp; omega

private theorem pathLength {f read base limit} (g : Graph f read base limit) (s : Nat) :
    (g.path s).length ≤ limit := by
  by_cases empty : g.path s = []
  · simp [empty]
  have sub : g.path s ⊆ List.range limit := fun _ h => List.mem_range.mpr (pathBound g s _ h)
  simpa using length_le_of_nodup_subset (g.valid s empty).2 sub

/-- Every symbol along any source-selected bucket path lies inside the returned count. -/
theorem sysvExportCount_covers {f read addr bucketCount limit} {heads : ByteArray}
    (rh : read (addr+8) (4*bucketCount) = .ok heads)
    (g : Graph f read (addr+8+4*bucketCount) limit)
    (roots : ∀ j < bucketCount, let s := f.read heads (4*j) 4
      s ≠ 0 → g.path s ≠ []) :
    ∃ count, sysvExportCount f read addr bucketCount limit = .ok count ∧
      ∀ j < bucketCount, ∀ k ∈ g.path (f.read heads (4*j) 4), k < count := by
  obtain ⟨d,m,run,_,cov⟩ := buckets g heads bucketCount 0 0 {}
    (fun j _ hj => ⟨roots j (by simpa using hj),pathLength g _⟩)
    (by simp)
  refine ⟨d,?_,fun j hj => cov j (by omega) (by simpa using hj)⟩
  simp only [sysvExportCount,rh,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.add_one_sub_one,Nat.div_one]
  change (do let st ← forIn (List.range' 0 bucketCount) (MProd.mk 0 (∅ : Seen))
               (bucket f read (addr+8+4*bucketCount) limit heads)
             return st.fst) = _
  rw [run]
  rfl

/-- Actual nonzero linked ordinals, directly from the decoded head and chain words. -/
inductive Reach (f : Format) (read : Nat → Nat → Except String ByteArray) (base head : Nat) :
    Nat → Prop where
  | head : head ≠ 0 → Reach f read base head head
  | link {s w} : Reach f read base head s → read (base+4*s) 4 = .ok w →
      f.read w 0 4 ≠ 0 → Reach f read base head (f.read w 0 4)

private theorem reachPath {f read base limit head s} (g : Graph f read base limit)
    (active : head ≠ 0 → g.path head ≠ []) (h : Reach f read base head s) :
    g.path s ≠ [] ∧ (g.path s ⊆ g.path head) := by
  induction h with
  | head nz => exact ⟨active nz, fun _ h => h⟩
  | @link s w _ rd nz ih =>
    obtain ⟨other,ro,eqp,next⟩ := g.edge s ih.1
    have eq : w = other := Except.ok.inj (rd.symm.trans ro)
    subst other
    exact ⟨next nz,fun k hk => ih.2 (by simp [eqp,hk])⟩

theorem sysvExportCount_reachable {f read addr bucketCount limit} {heads : ByteArray}
    (rh : read (addr+8) (4*bucketCount) = .ok heads)
    (g : Graph f read (addr+8+4*bucketCount) limit)
    (roots : ∀ j < bucketCount, let s := f.read heads (4*j) 4
      s ≠ 0 → g.path s ≠ []) :
    ∃ count, sysvExportCount f read addr bucketCount limit = .ok count ∧
      ∀ j < bucketCount, ∀ s, Reach f read (addr+8+4*bucketCount) (f.read heads (4*j) 4) s →
        s < count := by
  obtain ⟨n,run,covers⟩ := sysvExportCount_covers rh g roots
  refine ⟨n,run,?_⟩
  intro j hj s reach
  obtain ⟨active,sub⟩ := reachPath g (roots j hj) reach
  obtain ⟨w,_,eqp,_⟩ := g.edge s active
  exact covers j hj s (sub (by simp [eqp]))

end Patchelf.Elf.MappedVersym.SysV

#print axioms Patchelf.Elf.MappedVersym.SysV.sysvExportCount_reachable
