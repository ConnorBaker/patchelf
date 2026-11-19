import SourceSectionTable
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore SectionVersions SharedDocument

abbrev sectionWire (order : ByteOrder) (r : Section) := (Schema.interpret order (sectionTable .elf64)).symm r

def ownedWire (order : ByteOrder) (r : Section) (l : Location) (j : Fin 64) : UInt8 :=
  if h : 16 ≤ j.val ∧ j.val < 24 then (scalar64 order).symm (UInt64.ofNat l.address) ⟨j.val-16,by omega⟩
  else if h : 24 ≤ j.val ∧ j.val < 32 then (scalar64 order).symm (UInt64.ofNat l.offset) ⟨j.val-24,by omega⟩
  else if h : 32 ≤ j.val ∧ j.val < 40 then (scalar64 order).symm (UInt64.ofNat l.size) ⟨j.val-32,by omega⟩
  else sectionWire order r j

theorem scalar64_ofNat (order : ByteOrder) (n : Nat) :
    (scalar order 8).symm (Fin.ofNat _ n) = (scalar64 order).symm (UInt64.ofNat n) := by
  apply congrArg (scalar order 8).symm
  apply Fin.ext
  change n % (256^8) = (UInt64.ofNat n).toNat
  simp

theorem owned_old (order : ByteOrder) (r : Section) (l : Location) (j : Fin 64)
    (h : j.val < 16 ∨ 40 ≤ j.val) : ownedWire order r l j = sectionWire order r j := by
  unfold ownedWire
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

theorem section_semantic (order : ByteOrder) (r : Section) (l : Location) :
    Schema.interpret order (sectionTable .elf64) (ownedWire order r l) = atLocation r l := by
  let old := sectionWire order r
  have revertRow : Schema.interpret order (sectionTable .elf64) old = r := Equiv.apply_symm_apply _ _
  have f0 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).1 = (atLocation r l).1 := by
    change _ = r.1
    rw [←congrArg (fun row : Section => row.1) revertRow]
    apply congrArg (scalar order 4)
    funext k
    change ownedWire order r l ⟨k.val,_⟩ = old ⟨k.val,_⟩
    apply owned_old
    have hk := k.isLt
    dsimp only
    omega
  have f1 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.1 = (atLocation r l).2.1 := by
    change _ = r.2.1
    rw [←congrArg (fun row : Section => row.2.1) revertRow]
    apply congrArg (scalar order 4)
    funext k
    change ownedWire order r l ⟨4+(k.val),_⟩ = old ⟨4+(k.val),_⟩
    apply owned_old
    have hk := k.isLt
    dsimp only
    omega
  have f2 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.2.1 = (atLocation r l).2.2.1 := by
    change _ = r.2.2.1
    rw [←congrArg (fun row : Section => row.2.2.1) revertRow]
    apply congrArg (scalar order 8)
    funext k
    change ownedWire order r l ⟨4+(4+(k.val)),_⟩ = old ⟨4+(4+(k.val)),_⟩
    apply owned_old
    have hk := k.isLt
    change k.val < 8 at hk
    dsimp only
    omega
  have f3 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.2.2.1 = (atLocation r l).2.2.2.1 := by
    change _ = Fin.ofNat (256^8) l.address
    apply (scalar order 8).eq_symm_apply.mp
    change (fun k : Fin 8 => ownedWire order r l ⟨4+(4+(8+(k.val))),by have := k.isLt; omega⟩) = _
    rw [scalar64_ofNat]
    funext k
    have := k.isLt
    unfold ownedWire
    repeat' split <;> try (exfalso; simp_all only; omega)
    apply congrArg ((scalar64 order).symm _)
    apply Fin.ext
    dsimp only
    omega
  have f4 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.2.2.2.1 = (atLocation r l).2.2.2.2.1 := by
    change _ = Fin.ofNat (256^8) l.offset
    apply (scalar order 8).eq_symm_apply.mp
    change (fun k : Fin 8 => ownedWire order r l ⟨4+(4+(8+(8+(k.val)))),by have := k.isLt; omega⟩) = _
    rw [scalar64_ofNat]
    funext k
    have := k.isLt
    unfold ownedWire
    repeat' split <;> try (exfalso; simp_all only; omega)
    apply congrArg ((scalar64 order).symm _)
    apply Fin.ext
    dsimp only
    omega
  have f5 : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.2.2.2.2.1 = (atLocation r l).2.2.2.2.2.1 := by
    change _ = Fin.ofNat (256^8) l.size
    apply (scalar order 8).eq_symm_apply.mp
    change (fun k : Fin 8 => ownedWire order r l ⟨4+(4+(8+(8+(8+(k.val))))),by have := k.isLt; omega⟩) = _
    rw [scalar64_ofNat]
    funext k
    have := k.isLt
    unfold ownedWire
    repeat' split <;> try (exfalso; simp_all only; omega)
    apply congrArg ((scalar64 order).symm _)
    apply Fin.ext
    dsimp only
    omega
  have tail : (Schema.interpret order (sectionTable .elf64) (ownedWire order r l)).2.2.2.2.2.2 = (atLocation r l).2.2.2.2.2.2 := by
    change _ = r.2.2.2.2.2.2
    rw [←congrArg (fun row : Section => row.2.2.2.2.2.2) revertRow]
    apply congrArg (Schema.interpret order [(.link,4),(.info,4),(.alignment,8),(.entrySize,8)])
    funext k
    apply owned_old
    right
    change 40 ≤ 4+(4+(8+(8+(8+(8+k.val)))))
    omega
  exact Prod.ext f0 (Prod.ext f1 (Prod.ext f2 (Prod.ext f3 (Prod.ext f4 (Prod.ext f5 tail)))))

theorem sectionWire_placed (order : ByteOrder) (r : Section) (l : Location) (j : Fin 64) :
    sectionWire order (atLocation r l) j = ownedWire order r l j := by
  exact congrFun ((Schema.interpret order (sectionTable .elf64)).symm_apply_eq.mpr (section_semantic order r l).symm) j
end ElfDenotation.NamedSectionTable
