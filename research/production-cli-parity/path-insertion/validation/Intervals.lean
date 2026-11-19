import ZeroGeometry
import Patchelf.Elf.SectionOps
namespace Patchelf.Research.ProductionInsertion.Growth
open Elf Elf.Layout
variable {src dst : ElfFile}

def separate (a b : SectionRange) : Prop :=
  a.kind = ShType.SHT_NOBITS ∨ b.kind = ShType.SHT_NOBITS ∨
  a.kind = ShType.SHT_NULL ∨ b.kind = ShType.SHT_NULL ∨
  IntervalDisjoint a.off (a.off+a.len) b.off (b.off+b.len)

def outsideTable (off count : Nat) (a : SectionRange) : Prop :=
  a.kind = ShType.SHT_NOBITS ∨ a.kind = ShType.SHT_NULL ∨
  IntervalDisjoint off (off+count*shdrSize) a.off (a.off+a.len)

private theorem separate_comm (a b : SectionRange) : separate a b ↔ separate b a := by
  simp only [separate,IntervalDisjoint, or_comm,or_left_comm]

private theorem pairwise (e : ElfFile) : e.sectionsNonOverlapping ↔
    ∀ i j : Fin e.sections.size, i ≠ j → separate (range e.sections[i]) (range e.sections[j]) := by
  constructor
  · intro old i j h
    exact old i i.isLt j j.isLt (fun eq => h (Fin.ext eq))
  · intro all i hi j hj h
    exact all ⟨i,hi⟩ ⟨j,hj⟩ (fun eq => h (congrArg Fin.val eq))

private theorem outside (e : ElfFile) : e.shdrSectionDisjoint ↔ ∀ i : Fin e.sections.size,
    outsideTable e.header.shoff.val e.sections.size (range e.sections[i]) := by
  simp only [ElfFile.shdrSectionDisjoint,Fin.forall_iff,outsideTable,range]
  rfl

/-- Only the relocated pool and the newly active DYNAMIC row consume new
section/storage room. These tests inspect the proposed locations and old
section records, without consulting the generated file or rechecking old pairs. -/
structure Free (g : Growth src) : Prop where
  pair : ∀ i j, i = g.pool ∨ i = g.dynamic → i ≠ j → separate (g.rangeAfter i) (g.rangeAfter j)
  table : ∀ i, i = g.pool ∨ i = g.dynamic →
    outsideTable src.header.shoff.val src.sections.size (g.rangeAfter i)

theorem disjoint (g : Growth src) (b : g.Binding dst) (free : g.Free)
    (old : src.sectionsNonOverlapping) : dst.sectionsNonOverlapping := by
  apply (pairwise dst).mpr
  intro ii jj neq
  let i : Fin src.sections.size := ii.cast b.ns
  let j : Fin src.sections.size := jj.cast b.ns
  have diff : i ≠ j := fun eq => neq (Fin.ext (congrArg (fun x : Fin src.sections.size => x.val) eq))
  rw [show range dst.sections[ii] = _ from b.sectionRow i,show range dst.sections[jj] = _ from b.sectionRow j]
  by_cases ci : i=g.pool ∨ i=g.dynamic
  · exact free.pair i j ci diff
  by_cases cj : j=g.pool ∨ j=g.dynamic
  · exact (separate_comm _ _).mpr (free.pair j i cj (Ne.symm diff))
  simpa only [rangeAfter, if_neg (fun h => ci (Or.inl h)), if_neg (fun h => ci (Or.inr h)),
    if_neg (fun h => cj (Or.inl h)), if_neg (fun h => cj (Or.inr h))] using (pairwise src).mp old i j diff

theorem tableDisjoint (g : Growth src) (b : g.Binding dst) (free : g.Free)
    (sho : dst.header.shoff = src.header.shoff) (old : src.shdrSectionDisjoint) : dst.shdrSectionDisjoint := by
  apply (outside dst).mpr
  intro ii
  let i : Fin src.sections.size := ii.cast b.ns
  rw [show range dst.sections[ii] = _ from b.sectionRow i,sho,b.ns]
  by_cases ci : i=g.pool ∨ i=g.dynamic
  · exact free.table i ci
  simpa only [rangeAfter, if_neg (fun h => ci (Or.inl h)), if_neg (fun h => ci (Or.inr h))]
    using (outside src).mp old i

theorem congruence (g : Growth src) (b : g.Binding dst) (old : src.segmentCongruence) :
    dst.segmentCongruence := by
  intro j hj t
  let k : Fin src.phdrs.size := ⟨j,by have := b.np; omega⟩
  have eq : dst.phdrs[j] = _ := b.program k
  rw [eq] at t ⊢
  exact old k k.isLt t

private def agrees (e : ElfFile) (sel : Option Nat) (kind : PhType) :=
  match sel with
  | none => True
  | some i => ∀ (hi : i<e.sections.size) (j : Nat) (hj : j<e.phdrs.size),
    e.phdrs[j].type = kind → e.phdrs[j].offset = e.sections[i].offset

private theorem transferAgreement (g : Growth src) (b : g.Binding dst) (kind : PhType)
    (sel : Option Nat) (fixed : sel ≠ some g.pool.val)
    (old : agrees src sel kind) : agrees dst sel kind := by
  cases sel with
  | none => trivial
  | some i =>
    intro hi j hj type
    let k : Fin src.sections.size := ⟨i,by have := b.ns; omega⟩
    let l : Fin src.phdrs.size := ⟨j,by have := b.np; omega⟩
    have keep : k ≠ g.pool := fun h => fixed (congrArg some (congrArg Fin.val h))
    have ph : dst.phdrs[j] = _ := b.program l
    have so := congrArg SectionRange.off (b.sectionRow k)
    change dst.sections[i].offset.val = _ at so
    have same : (g.rangeAfter k).off = src.sections[k].offset.val := by
      unfold rangeAfter
      rw [if_neg keep]
      split <;> rfl
    rw [ph] at type ⊢
    exact congrArg FileOffset.mk (by
      rw [so,same]
      exact congrArg FileOffset.val (old k.isLt l l.isLt type))

theorem dynamicSelector (g : Growth src) (b : g.Binding dst) : dst.dynamicIdx = src.dynamicIdx := by
  apply ElfFile.firstIdxWhereIn_congr _ _ _ b.ns
  intro i ht hs
  let k : Fin src.sections.size := ⟨i,hs⟩
  have eq := congrArg SectionRange.kind (b.sectionRow k)
  have same : (g.rangeAfter k).kind = src.sections[k].type := by
    unfold rangeAfter
    split <;> first | rfl | split <;> rfl
  change dst.sections[i].type = _ at eq
  simp only [eq,same]; rfl

theorem agreements (g : Growth src) (b : g.Binding dst)
    (di : src.dynamicIdx ≠ some g.pool.val)
    (ip : dst.interpIdx = src.interpIdx) (ii : src.interpIdx ≠ some g.pool.val)
    (d : src.ptDynamicAgreement) (i : src.ptInterpAgreement) :
    dst.ptDynamicAgreement ∧ dst.ptInterpAgreement := by
  change agrees dst dst.dynamicIdx _ ∧ agrees dst dst.interpIdx _
  rw [dynamicSelector g b,ip]
  exact ⟨transferAgreement g b _ _ di d,transferAgreement g b _ _ ii i⟩

end Patchelf.Research.ProductionInsertion.Growth
