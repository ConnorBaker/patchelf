import Patchelf.Elf.PoolGrowth
namespace Patchelf.Elf.ProgramTableOrigin
open Layout

theorem roundUp_at_base (ha : 0 < align) (hb : base % align = 0) :
    roundUp (base + off) align = base + roundUp off align := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  simp only [roundUp,if_neg (Nat.ne_of_gt ha)]
  rw [show align*k + off + align - 1 = (off + align - 1) + align*k by omega,
    Nat.add_mul_div_left _ _ ha,Nat.add_mul,Nat.mul_comm k align,Nat.add_comm]

def tableAlign (e : ElfFile) (page : Option Nat) :=
  match page with
  | some n => max n (maxPtLoadAlign e.phdrs)
  | none => maxPtLoadAlign e.phdrs

/-- The program-header array produced by the actual relocated-table constructor
    ends in a LOAD mapping the entire serialized table at the image-base address. -/
theorem shared_origin (e : ElfFile) (page : Option Nat) (base : Nat)
    (ha : 0 < tableAlign e page) (hb : base % tableAlign e page = 0)
    (active : relocatedTableBase? e (tableAlign e page) (currentFileEnd e) (maxPtLoadVaddrEnd e.phdrs) = some base) :
    let result := growEOFWithFreshPtLoadReloc page e true
    ∃ load, result.phdrs.back? = some load ∧ load.type = PhType.PT_LOAD ∧
      load.offset = result.header.phoff ∧ load.vaddr.val = base + result.header.phoff.val ∧
      result.phdrs.size * phdrSize ≤ load.filesz.val := by
  have coords : (relocatedTableFloors e (tableAlign e page) true).val =
      (max (currentFileEnd e) (maxPtLoadVaddrEnd e.phdrs - base),
       base + max (currentFileEnd e) (maxPtLoadVaddrEnd e.phdrs - base)) := by
    unfold relocatedTableFloors
    dsimp only
    rw [active]
    rfl
  refine ⟨_, Array.back?_push .., rfl, rfl, ?_, ?_⟩
  · change roundUp (relocatedTableFloors e (tableAlign e page) true).val.2 (tableAlign e page) =
      base + roundUp (relocatedTableFloors e (tableAlign e page) true).val.1 (tableAlign e page)
    rw [coords]
    exact roundUp_at_base ha hb
  · change (growEOFWithFreshPtLoadReloc page e true).phdrs.size * phdrSize ≤
      (e.phdrs.size + 1) * phdrSize + _
    simp only [growEOFWithFreshPtLoadReloc, Array.size_push, reloc_inner_size]
    apply Nat.le_add_right

#print axioms shared_origin
end Patchelf.Elf.ProgramTableOrigin
