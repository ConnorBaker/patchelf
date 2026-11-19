import GapProgramAction
import ScalarProgramMeaning
import ProgramTableWire

namespace ElfDenotation.GapProgramAction.Bridge
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDefinitionProbe
open GapInsertion SharedDocument

abbrev Bytes8 := Fin 8 → UInt8

def writeLanes (order : ByteOrder) : List (Nat × Nat) → (Nat → Bytes8) → Nat → Bytes8
  | [], before => before
  | (lane,val)::rest, before => writeLanes order rest (fun q =>
      if q = lane then (scalar64 order).symm (UInt64.ofNat val) else before q)

theorem scalarOverlay_lanes (order : ByteOrder) (base : Nat) (assignments : List (Nat × Nat))
    (source : Nat → UInt8) (q : Nat) (j : Fin 8) :
    scalarOverlay order (assignments.map (fun p => (base+8*p.1,p.2))) source (base+8*q+j.val) =
      writeLanes order assignments (fun lane k => source (base+8*lane+k.val)) q j := by
  induction assignments generalizing source q j with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨lane,val⟩
    simp only [List.map_cons,scalarOverlay,writeLanes]
    rw [ih]
    congr 1
    funext l k
    simp only [scalarPut]
    by_cases h : l = lane
    · subst l
      rw [ite_eq_left rfl]
      rw [dite_eq_left (by have := k.isLt; omega)]
      apply congrArg ((scalar64 order).symm (UInt64.ofNat val))
      apply Fin.ext
      simp
    · rw [ite_eq_right h, dite_eq_right (by have := k.isLt; omega)]

theorem scalar64_word (order : ByteOrder) (n : Nat) (w : Word .elf64)
    (computed : GapProgramAction.word n = .ok w) :
    (scalar order 8).symm w = (scalar64 order).symm (UInt64.ofNat n) := by
  unfold GapProgramAction.word boundedWord at computed
  split at computed
  next fit =>
    cases computed
    apply congrArg (scalar order 8).symm
    apply Fin.ext
    change n = (UInt64.ofNat n).toNat
    simp [Nat.mod_eq_of_lt fit]
  next => cases computed
end ElfDenotation.GapProgramAction.Bridge
