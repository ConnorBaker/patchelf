import SuffixLaw
import RenameGoal
open Patchelf.Elf ClassView NeededReplacement ProviderSource
namespace ProviderSuffix
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private abbrev payload (p : ByteArray) (r : Nat × Nat) :=
  (r.1, (readRef p r).toOption.map Prod.snd)
private theorem projected (p : ByteArray) (rs : Array (Nat × Nat)) :
    MixedStorage.providerRef p rs = .ok ((rs.filter (fun r => pathStringTag r.1)).map (payload p)) := by
  obtain ⟨xs⟩ := rs
  simp only [MixedStorage.providerRef,readRefs,List.filterMapM_toArray]
  suffices h : List.filterMapM (m := Except String) (fun r =>
      if pathStringTag r.1 then some <$> pure (payload p r) else pure none) xs =
      .ok ((xs.filter (fun r => pathStringTag r.1)).map (payload p)) by
    rw [h]; change Except.ok _ = Except.ok _; congr 1; apply Array.toList_inj.mp; simp
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [map_pure] at ih
    cases b : pathStringTag h.1 <;> simp only [List.filterMapM_cons,b, Bool.false_eq_true,if_false,if_true, List.filter_cons, List.map_cons] <;> simp [ih] <;> rfl

private theorem rawIndex (seen : MixedStorage.providerRef p rs = .ok a)
    (member : (tag,some name) ∈ a) : ∃ i, (tag,i) ∈ rs ∧ readRef p (tag,i) = .ok (tag,name) := by
  rw [projected] at seen; cases seen
  obtain ⟨⟨k,i⟩,mem,eq⟩ := Array.mem_map.mp member
  obtain ⟨mem,_⟩ := Array.mem_filter.mp mem
  cases e : readRef p (k,i) with
  | error _ => simp [payload,e,Except.toOption] at eq
  | ok n =>
    obtain ⟨r,b⟩ := n
    simp [payload,e,Except.toOption] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨i,mem,?_⟩
    have tagRead := e
    unfold readRef at e; split at e <;> try contradiction
    cases e; exact tagRead

abbrev visible (text : ByteArray) := (StringTable.findNullFrom text 0 0).getD text

/-- In every final ELF whose first registered mapped role satisfies the actual
    original-to-final path request, the retained FILTER and RUNPATH cannot all
    retain the specified relative offset if the visible suffix would disagree. -/
theorem renamedIndices {v : View} {rs : Array (Nat × Nat)} {p : ByteArray} {ps : List StoredNeeded.Names}
    (nonempty : text.isEmpty = false) (within : k ≤ (visible text).size)
    (diff : (visible text).extract k (visible text).size ≠ old)
    (ok : goal (some text) ps (oldL :: oldM :: oldTail) (newL :: renameProviderRefs qs names :: newTail) = true)
    (live : (0x7fffffff,some old) ∈ oldM)
    (tables : v.mappedStringTable file ls origin = .ok (rs,addr,p))
    (read : v.mappedRefsWith file ls origin MixedStorage.providerRef = .ok names) :
    ∃ i j, (29,i) ∈ rs ∧ (0x7fffffff,j) ∈ rs ∧ j ≠ i+k := by
  have meaning := eq_of_beq (α := List (PathRoleValue (Option ByteArray))) ok
  have atRole := congrArg (·[1]?) meaning
  simp only [pathGoal,List.map_cons,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at atRole
  have agreed : observePathRole (renameProviderRefs qs names) = (observePathRole (renameProviderRefs ps oldM)).setPath 29
      (some (visible text)) false := by simpa only [nonempty] using atRole
  have req := congrArg PathRoleValue.paths agreed
  have hold := congrArg PathRoleValue.retained agreed
  have path : (29,some (visible text)) ∈ renameProviderRefs qs names := by
    have mem : (29,some (visible text)) ∈ (observePathRole (renameProviderRefs qs names)).paths := by
      rw [req]; simp [PathRoleValue.setPath]
    rw [observe_eq] at mem; exact (Array.mem_filter.mp mem).1
  have retained : (0x7fffffff,some old) ∈ renameProviderRefs qs names := by
    have mem : (0x7fffffff,some old) ∈ (observePathRole (renameProviderRefs qs names)).retained := by
      rw [hold]; simp only [PathRoleValue.setPath,observe_eq,Array.mem_filter]
      exact ⟨Array.mem_map.mpr ⟨_,live,rfl⟩,by decide⟩
    rw [observe_eq] at mem; exact (Array.mem_filter.mp mem).1
  have decoded : MixedStorage.providerRef p rs = .ok names := by
    simpa [View.mappedRefsWith,tables,bind,Except.bind] using read
  have kept {tag : Nat} {val : Option ByteArray} (inert : tag ≠ 1)
      (h : (tag,val) ∈ renameProviderRefs qs names) : (tag,val) ∈ names := by
    obtain ⟨⟨j,b⟩,mem,e⟩ := Array.mem_map.mp h
    dsimp at e
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    simp [inert] at eq
    subst val; exact mem
  obtain ⟨i,h,ri⟩ := rawIndex decoded (kept (by decide) path)
  obtain ⟨j,hj,rj⟩ := rawIndex decoded (kept (by decide) retained)
  exact ⟨i,j,h,hj,realizedRows rfl ri rj within diff⟩
theorem acceptedIndices {v : View} {rs : Array (Nat × Nat)} {p : ByteArray} {ps : List StoredNeeded.Names}
    (nonempty : text.isEmpty = false) (within : k ≤ (visible text).size)
    (diff : (visible text).extract k (visible text).size ≠ old)
    (ok : goal (some text) ps (oldL :: oldM :: oldTail) (newL :: names :: newTail) = true)
    (live : (0x7fffffff,some old) ∈ oldM)
    (tables : v.mappedStringTable file ls origin = .ok (rs,addr,p))
    (read : v.mappedRefsWith file ls origin MixedStorage.providerRef = .ok names) :
    ∃ i j, (29,i) ∈ rs ∧ (0x7fffffff,j) ∈ rs ∧ j ≠ i+k := by
  have eq : renameProviderRefs [] names = names := by
    change names.map _ = names
    conv => rhs; rw [← Array.map_id names]
    apply Array.map_congr_left
    rintro ⟨t,n⟩ _
    cases n <;> by_cases h : t = 1 <;> simp [h,StoredNeeded.rename]
  exact renamedIndices (qs := []) nonempty within diff (by rwa [eq]) live tables read

end ProviderSuffix
#print axioms ProviderSuffix.renamedIndices
