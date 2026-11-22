import Ownership
import RestoreGrow
open Patchelf Elf FileTrailer
namespace Restored
def unowned (o : Ownership) (r : Interval) :=
  !o.ranges.any (fun s => r.start<s.stop && s.start<r.stop)

theorem readRights (header : 64≤r.start) (pe : ParsedElf)
    (head : Parse.parseHeader b=.ok pe.elf.header) (free : unowned (ownership b pe.elf) r=true) :
    Rights b pe.elf.header r := by
  simp only [unowned,Bool.not_eq_true'] at free
  simp at free
  let h:=pe.elf.header
  have outside (p n : Nat) (mem : n≠0 → ⟨p,p+n⟩ ∈ (ownership b pe.elf).ranges) : Apart r p n := by
    by_cases zero : n=0
    · exact Or.inl zero
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp (mem zero)
    have f := free i hi
    rw [eq] at f
    unfold Apart
    simp only at f
    omega
  obtain ⟨_,pb,sb⟩ := Parse.header_ranges head
  have pw : h.phentsize.toNat=56 := pe.isValid.header_counts.2.2.1
  have sw : h.shentsize.toNat=64 := pe.isValid.header_counts.2.2.2.1
  refine ⟨Or.inr (Or.inl header),pb,?_,sb,?_,?_⟩
  · apply outside
    intro nz
    apply (ranges ..).mpr
    right;left
    change _ ∧ _ = Interval.mk h.phoff.val (h.phoff.val + h.phnum.toNat*h.phentsize.toNat)
    rw [pw]; exact ⟨nz,rfl⟩
  · apply outside
    intro nz
    apply (ranges ..).mpr
    right;right;left
    change _ ∧ _ = Interval.mk h.shoff.val (h.shoff.val + h.shnum.toNat*h.shentsize.toNat)
    rw [sw]; exact ⟨nz,rfl⟩
  · intro sh mem live stored
    apply outside
    intro nz
    exact (ranges ..).mpr (.inr (.inr (.inr (.inl ⟨sh,mem,live,stored,nz,rfl⟩))))
end Restored
