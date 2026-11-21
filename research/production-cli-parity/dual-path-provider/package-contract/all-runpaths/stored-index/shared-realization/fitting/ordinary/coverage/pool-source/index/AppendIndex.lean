import IndexInput
import CountedPrefix
open Patchelf Elf ClassView StoredNeeded
namespace PoolIndex
def visible (raw : ByteArray) := raw.extract 0 (raw.data.findIdx (· == 0))
def reset (sites : Array PathIndex) (n : Nat) := sites.map fun site => {site with old := n}
def picked (sites : Array PathIndex) (n : Nat) := sites.toList.map fun s => (s,n)
abbrev Common (s : PathIndex) (old raw : ByteArray) :=
  s.pool.bytes=old++raw.push 0 ∧ (s.counted=none ∨ s.counted=some raw)

theorem fits (ok : ∀ s ∈ sites, Common s old raw) (field : Span) :
    PathIndex.fits sites (visible raw) field old.size #[] = true := by
  apply Array.all_eq_true'.mpr
  intro ⟨s,text⟩ hm
  obtain ⟨⟨site,k⟩,z,e⟩ := Array.mem_filterMap.mp hm
  change (if site.field == field then some (site,((#[] : Array ByteArray)[k]?).getD (visible raw)) else none) = some (s,text) at e
  split at e <;> simp_all only [Array.getElem?_empty,Option.getD_none,Option.some.injEq,Prod.mk.injEq,reduceCtorEq]
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨_,bound,eq⟩ := Array.mem_zipIdx z
  have member : site ∈ sites := eq ▸ Array.getElem_mem ..
  obtain ⟨pool,counted⟩ := ok site member
  have tail := PoolAppend.countedTail old raw
  rcases counted with no|yes
  · have read : site.pool.lookup old.size=some (visible raw) := by
      cases site with | mk f st prev ct =>
        cases st
        simp only at pool ⊢
        rw [pool]
        exact (StringTable.lookup_of_stored_bytes _ _ _ tail).trans (congrArg some (StringTable.getD_eq_findIdx raw))
    simp [no,Site.matchesWindows_eq,Site.names,read]
  · letI : LawfulBEq ByteArray := byteArrayLawfulBEq
    simp [yes,pool,tail]

theorem resources {sites : Array PathIndex} {src raw old : ByteArray}
    (ok : ∀ s ∈ sites, Common s old raw)
    (licensed : LicensedAfter src first (PathIndex.words f (picked (reset sites old.size) old.size) ++ fixed) frame) :
    PathIndex.Resources f (emit src first) (visible raw) (reset sites old.size) allowed
      (picked (reset sites old.size) old.size) fixed frame #[] := by
  have common : ∀ r ∈ reset sites old.size, Common r old raw ∧ r.old=old.size := by
    intro r member
    obtain ⟨s,mem,rfl⟩ := Array.mem_map.mp member
    exact ⟨ok s mem,rfl⟩
  refine ⟨⟨by simp [picked,Function.comp_def],?_⟩,license_eq.mp licensed⟩
  intro s i mem
  obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
  cases e
  obtain ⟨_,atOld⟩ := common _ (Array.mem_toList_iff.mp hr)
  refine ⟨Or.inl ⟨?_,atOld.symm⟩,fun ne => False.elim (ne atOld)⟩
  rw [atOld]
  exact fits (fun s h => (common s h).1) _

theorem index (xs : List PathIndex) : PathIndex.linkedIndex linked n (xs.map (fun s => (s,n)))=n := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [List.map_cons,PathIndex.linkedIndex,List.foldl_cons,ite_self] using ih

end PoolIndex
