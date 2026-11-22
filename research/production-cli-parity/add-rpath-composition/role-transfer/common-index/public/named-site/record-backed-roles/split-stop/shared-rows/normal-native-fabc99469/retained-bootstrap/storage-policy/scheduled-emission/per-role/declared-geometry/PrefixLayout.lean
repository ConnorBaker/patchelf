import DeclaredPrefix
import CoverLookup
open Patchelf Elf ClassView StoredNeeded EarlierRoot
open Layout
namespace PrefixAdd
private abbrev skip (a : Elf.Section) := a.type = ShType.SHT_NOBITS ∨ a.type = ShType.SHT_NULL ∨ a.flags &&& ElfFile.SHF_ALLOC = 0
private abbrev endS (a : Elf.Section) := a.offset.val+a.encodedSize
private abbrev endP (p : ProgramHeader) := p.offset.val+p.filesz.val

/-- Expanded LOADs retain their offset/VA bias, alignment and original byte extent. -/
private abbrev expanded (a b : ProgramHeader) := a.type = b.type ∧
  (a.type = PhType.PT_LOAD → b.offset.val ≤ a.offset.val ∧ endP a ≤ endP b ∧ b.align=a.align ∧
   b.offset.val + a.vaddr.val = a.offset.val + b.vaddr.val)

private theorem congruent {a b : ProgramHeader} (rows : expanded a b) (load : b.type = PhType.PT_LOAD)
    (old : a.align.val ≤ 1 ∨ a.offset.val % a.align.val = a.vaddr.val % a.align.val) :
    b.align.val ≤ 1 ∨ b.offset.val % b.align.val = b.vaddr.val % b.align.val := by
  obtain ⟨_,_,align,bias⟩ := rows.2 (rows.1.trans load)
  rw [align]
  rcases old with small | same
  · exact Or.inl small
  · obtain ⟨x,y,eq⟩ := Nat.mod_eq_mod_iff.mp same
    exact Or.inr (Nat.mod_eq_mod_iff.mpr ⟨x,y,by omega⟩)

def Model.layout (m : Model (src:=src) q) (old : ElfFile) (d s lo hi : Nat) :
    Except String (PLift (∀ (valid : m.elf.IsValid), validateLayoutWithSupport m.elf valid (true,true) false = .ok ())) := do
  let ⟨plen⟩ ← needProof (m.ph.size = old.phdrs.size) "program roster changed"
  let ⟨rows⟩ ← needProof (∀ j (h : j < m.ph.size), expanded (old.phdrs[j]'(by omega)) m.ph[j])
    "LOAD extent, alignment, kind or bias changed"
  let ⟨good⟩ ← needProof (old.segmentCongruence ∧ old.sectionFileInSomePtLoad) "original LOAD coverage"
  let ⟨interp⟩ ← needProof (∀ i (h : i < old.phdrs.size), old.phdrs[i].type ≠ PhType.PT_INTERP)
    "interpreter-bearing source"
  let ⟨counts⟩ ← needProof (m.ss.size = old.sections.size) "typed section roster changed"
  let ⟨sections⟩ ← needProof (∀ i (h : i < m.ss.size), ¬skip m.ss[i] →
    if i=d ∨ i=s then lo ≤ m.ss[i].offset.val ∧ endS m.ss[i] ≤ hi
    else let a := old.sections[i]'(by omega)
         ¬skip a ∧ a.offset.val ≤ m.ss[i].offset.val ∧ endS m.ss[i] ≤ endS a)
    "typed section exceeds the original extent or the offered prefix"
  let ⟨own⟩ ← needProof (∃ (j : Nat) (h : j < m.ph.size), m.ph[j].type=PhType.PT_LOAD ∧
    m.ph[j].offset.val=lo ∧ hi ≤ endP m.ph[j]) "prefix lacks its extended LOAD"
  let ⟨role⟩ ← needProof (m.elf.dynamicIdx=some d ∧ ∀ h : d < m.ss.size, m.ss[d].offset.val=lo)
    "typed DYNAMIC not at the selected cut"
  let phase (j : Nat) (h : j < m.ph.size) := (old.phdrs[j]'(show j < old.phdrs.size by omega)).type
  let ⟨dyn⟩ ← needProof (∀ j (h : j < m.ph.size), phase j h=PhType.PT_DYNAMIC →
    m.ph[j].offset.val=lo) "DYNAMIC program missed the cut"
  return ⟨by
    intro valid
    have inter : m.elf.ptInterpAgreement := by
      unfold ElfFile.ptInterpAgreement; split
      · trivial
      · intro h j hj kind
        exact (interp j (by change j < m.ph.size at hj; omega) ((rows j hj).1.trans kind)).elim
    have dynOK : m.elf.ptDynamicAgreement := by
      unfold ElfFile.ptDynamicAgreement
      rw [role.1]
      intro hd j hj kind
      have := dyn j hj ((rows j hj).1.trans kind)
      exact congrArg FileOffset.mk (this.trans (role.2 hd).symm)
    have c : m.elf.segmentCongruence := fun j hj kind =>
      congruent (rows j hj) kind (good.1 j (by change j < m.ph.size at hj; omega) ((rows j hj).1.trans kind))
    have covered : m.elf.sectionFileInSomePtLoad := by
      intro i ii
      unfold ElfFile.sectionInSomePtLoad
      by_cases free : skip m.ss[i]
      · rcases free with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
      · right; right; right
        have b := sections i ii free
        by_cases moved : i=d ∨ i=s
        · rw [if_pos moved] at b
          obtain ⟨j,hj,type,offset,last⟩ := own
          exact ⟨j,hj,type,offset ▸ b.1,Nat.le_trans b.2 last⟩
        · rw [if_neg moved] at b
          have prev := good.2 i (by change i < m.ss.size at ii; omega)
          rcases prev with n | n | n | ⟨j,hj,ty,start,last⟩
          · exact (b.1 (.inl n)).elim
          · exact (b.1 (.inr (.inl n))).elim
          · exact (b.1 (.inr (.inr n))).elim
          · have hn : j < m.ph.size := by omega
            obtain ⟨st,en,_,_⟩ := (rows j hn).2 ty
            exact ⟨j,hn,(rows j hn).1.symm.trans ty,Nat.le_trans st (Nat.le_trans start b.2.1),Nat.le_trans b.2.2 (Nat.le_trans last en)⟩
    have lookup := (Patchelf.Research.ProductionInsertion.coverage_lookup m.elf).mpr covered
    simp [validateLayoutWithSupport,inter,dynOK,c,lookup]⟩
end PrefixAdd
