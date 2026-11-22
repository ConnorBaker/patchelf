import CleanTyped
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image
namespace CleanValidity

/-- All old LOADs still cover their old intervals. A moved allocated section
only needs backing for its new interval. Unrelated opaque contents may change. -/
def loads (old fresh : ElfFile) (pi : Nat) : E (PLift fresh.sectionFileInSomePtLoad) := do
  let ⟨original⟩ ← demand old.sectionFileInSomePtLoad "source allocated section outside LOAD"
  let ⟨sc⟩ ← demand (fresh.sections.size=old.sections.size) "source section count"
  let ⟨pc⟩ ← demand (fresh.phdrs.size=old.phdrs.size) "source program count"
  let ⟨extend⟩ ← demand (∀ j : Fin old.phdrs.size,
    let p := old.phdrs[j.val]; let q := fresh.phdrs[j.val]'(pc.symm ▸ j.isLt)
    p.type=Layout.PhType.PT_LOAD → q.type=p.type ∧ q.offset.val≤p.offset.val ∧
      p.offset.val+p.filesz.val≤q.offset.val+q.filesz.val) "formerly backed LOAD interval lost"
  let ⟨kept⟩ ← demand (∀ i : Fin fresh.sections.size, i.val≠pi →
    let s := fresh.sections[i.val]; let a := old.sections[i.val]'(by simpa only [←sc] using i.isLt)
    s.type=a.type ∧ s.flags=a.flags ∧ a.offset.val≤s.offset.val ∧
      s.offset.val+s.encodedSize≤a.offset.val+a.encodedSize) "unrelated section changed backing"
  let ⟨pool⟩ ← demand (∀ hi : pi<fresh.sections.size, fresh.sectionInSomePtLoad pi hi) "new pool needs a covering LOAD"
  return ⟨by
    intro i hi
    by_cases eq : i=pi
    · exact eq ▸ pool (eq ▸ hi)
    obtain ⟨kind,flags,start,stop⟩ := kept ⟨i,hi⟩ eq
    rcases original i (sc ▸ hi) with nb | na | unallocated | ⟨j,hj,load,lo,hi'⟩
    · exact Or.inl (kind.trans nb)
    · exact Or.inr (Or.inl (kind.trans na))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [flags] using unallocated)))
    · have ⟨t,left,right⟩ := extend ⟨j,hj⟩ load
      exact Or.inr (Or.inr (Or.inr ⟨j,pc.symm ▸ hj,t.trans load,
        Nat.le_trans left (Nat.le_trans lo start),Nat.le_trans stop (Nat.le_trans hi' right)⟩))⟩

/-- The existing fitting validity proof discharges the same implementation fold. -/
theorem covered (e : ElfFile) (cover : e.sectionFileInSomePtLoad) : firstOutOfLoadSection e = none := by
  rw [firstOutOfLoadSection,Nat.fold_eq_finRange_foldl]
  apply List.foldlRecOn (motive := (· = none)) _ _ rfl
  intro x hx i _
  simp [hx,cover i.val i.isLt]

end CleanValidity
