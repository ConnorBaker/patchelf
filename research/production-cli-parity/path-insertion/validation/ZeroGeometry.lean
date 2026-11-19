import FiniteValidation
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.Layout

/-- Coordinates relevant to the zero-advance nonempty path-only specialization.
The extra terminator belongs to the new pool; the parsed dynamic array gains
one 16-byte entry, even when the declared section size stays fixed. -/
structure Growth (src : ElfFile) where
  pool : Fin src.sections.size
  dynamic : Fin src.sections.size
  owner : Fin src.phdrs.size
  pos : Nat
  requestBytes : Nat

namespace Growth
variable {src dst : ElfFile}
def poolSize (g : Growth src) := src.sections[g.pool].encodedSize + g.requestBytes + 1
def cut (g : Growth src) := src.phdrs[g.owner].offset.val + src.phdrs[g.owner].filesz.val
def extra (g : Growth src) := g.pos + g.poolSize - g.cut

structure SectionRange where
  kind : ShType
  flags : UInt64
  off : Nat
  len : Nat
  deriving DecidableEq

def range (s : Section) : SectionRange := ⟨s.type,s.flags,s.offset.val,s.encodedSize⟩

def rangeAfter (g : Growth src) (i : Fin src.sections.size) : SectionRange :=
  let old := range src.sections[i]
  if i = g.pool then {old with off := g.pos, len := g.poolSize}
  else if i = g.dynamic then {old with len := old.len+16}
  else old

/-- The observed fields of the parsed file, independent of the validation
decision. Other sections may contain updated symbol or pointer payloads. -/
structure Binding (g : Growth src) (dst : ElfFile) : Prop where
  ns : dst.sections.size = src.sections.size
  np : dst.phdrs.size = src.phdrs.size
  sectionRow : ∀ i : Fin src.sections.size, range (dst.sections[i.val]'(by have := i.isLt; omega)) = g.rangeAfter i
  program : ∀ j : Fin src.phdrs.size,
    dst.phdrs[j.val]'(by have := j.isLt; omega) =
      { src.phdrs[j] with
        filesz := ⟨src.phdrs[j].filesz.val + (if j=g.owner then g.extra else 0)⟩,
        memsz := ⟨src.phdrs[j].memsz.val + (if j=g.owner then g.extra else 0)⟩ }

/-- Pure source inputs. The old dynamic's spare row must fit in some
source file-backed LOAD. PT_DYNAMIC alone does not establish that property. -/
structure Room (g : Growth src) : Prop where
  beyond : g.cut ≤ g.pos
  load : src.phdrs[g.owner].type = PhType.PT_LOAD
  dynamicBacking : ∃ j : Fin src.phdrs.size,
    src.phdrs[j].type = PhType.PT_LOAD ∧
    src.phdrs[j].offset.val ≤ src.sections[g.dynamic].offset.val ∧
    src.sections[g.dynamic].offset.val + src.sections[g.dynamic].encodedSize + 16 ≤
      src.phdrs[j].offset.val + src.phdrs[j].filesz.val

private theorem coverage_range (e : ElfFile) (i : Fin e.sections.size) :
  e.sectionInSomePtLoad i.val i.isLt ↔
    (range e.sections[i]).kind = ShType.SHT_NOBITS ∨ (range e.sections[i]).kind = ShType.SHT_NULL ∨
    (range e.sections[i]).flags &&& ElfFile.SHF_ALLOC = 0 ∨
    ∃ j : Fin e.phdrs.size, e.phdrs[j].type = PhType.PT_LOAD ∧
      e.phdrs[j].offset.val ≤ (range e.sections[i]).off ∧
      (range e.sections[i]).off + (range e.sections[i]).len ≤ e.phdrs[j].offset.val + e.phdrs[j].filesz.val := by
  simp only [ElfFile.sectionInSomePtLoad,range,Fin.exists_iff]; rfl

theorem coverage (g : Growth src) (r : g.Room) (b : g.Binding dst)
    (old : src.sectionFileInSomePtLoad) : dst.sectionFileInSomePtLoad := by
  intro k hk
  let i : Fin src.sections.size := ⟨k,by have := b.ns; omega⟩
  rw [coverage_range dst ⟨k,hk⟩]
  change _ ∨ _ ∨ _ ∨ _
  rw [show range dst.sections[(⟨k,hk⟩ : Fin dst.sections.size)] = g.rangeAfter i from b.sectionRow i]
  have use (j : Fin src.phdrs.size) (t : src.phdrs[j].type = PhType.PT_LOAD)
      (left : src.phdrs[j].offset.val ≤ (g.rangeAfter i).off)
      (right : (g.rangeAfter i).off + (g.rangeAfter i).len ≤
        src.phdrs[j].offset.val + (src.phdrs[j].filesz.val + (if j=g.owner then g.extra else 0))) :
      ∃ j : Fin dst.phdrs.size, dst.phdrs[j].type = PhType.PT_LOAD ∧
        dst.phdrs[j].offset.val ≤ (g.rangeAfter i).off ∧
        (g.rangeAfter i).off + (g.rangeAfter i).len ≤ dst.phdrs[j].offset.val + dst.phdrs[j].filesz.val := by
    let j' : Fin dst.phdrs.size := ⟨j,by have := j.isLt; have := b.np; omega⟩
    exact ⟨j',by simpa only [show dst.phdrs[j'] = _ from b.program j] using t,
      by simpa only [show dst.phdrs[j'] = _ from b.program j] using left,
      by simpa only [show dst.phdrs[j'] = _ from b.program j] using right⟩
  by_cases pool : i = g.pool
  · apply Or.inr <| Or.inr <| Or.inr <| use g.owner r.load ?_ ?_
    · simp only [rangeAfter,if_pos pool]
      exact Nat.le_trans (Nat.le_add_right _ _) r.beyond
    · simp [rangeAfter,pool,extra,cut]; omega
  · by_cases dy : i = g.dynamic
    · obtain ⟨j,t,l,h⟩ := r.dynamicBacking
      apply Or.inr <| Or.inr <| Or.inr <| use j t ?_ ?_
      · simp only [rangeAfter,if_neg pool,if_pos dy,range]
        simpa only [dy] using l
      · simp only [rangeAfter,if_neg pool,if_pos dy,range,← Nat.add_assoc]
        rw [dy]
        exact Nat.le_trans h (Nat.le_add_right _ _)
    · rcases (coverage_range src i).mp (old i i.isLt) with nil | null | flags | ⟨j,t,l,h⟩
      · exact Or.inl (by simpa [rangeAfter,pool,dy] using nil)
      · exact Or.inr (Or.inl (by simpa [rangeAfter,pool,dy] using null))
      · exact Or.inr (Or.inr (Or.inl (by simpa [rangeAfter,pool,dy] using flags)))
      · apply Or.inr <| Or.inr <| Or.inr <| use j t ?_ ?_
        · simpa [rangeAfter,pool,dy] using l
        · simp only [rangeAfter,if_neg pool,if_neg dy,← Nat.add_assoc]
          exact Nat.le_trans h (Nat.le_add_right _ _)

end Growth
end Patchelf.Research.ProductionInsertion
