import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
set_option autoImplicit false
namespace OsAbiCheck
theorem assigned (b : ByteArray) (val : UInt8) (h : 7 < b.size) (i : Nat) :
    (b.set! 7 val)[i]? = if i = 7 then some val else b[i]? := by
  cases b with
  | mk a =>
    change (a.set! 7 val)[i]? = if i = 7 then some val else a[i]?
    change 7 < a.size at h
    simp [Array.set!,Array.getElem?_setIfInBounds,h,eq_comm]
/-- The former standalone writer, including refusal on any incompatible ownership. -/
theorem standalone (v : ClassView.View) (b : ByteArray) (code : UInt8) :
    setClassOsAbi v b code =
      (if code != b[7]! then
        if !v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩ then
          .ok (b.set! 7 code) else .error "EI_OSABI overlaps another ELF record"
       else .ok b) := by
  by_cases eq : code = b[7]!
  · simp [setClassOsAbi, eq]
    rfl
  · simp [setClassOsAbi, eq, ClassView.need]
    split <;> rfl

/-- An original-source sufficient condition for the real checked writer. -/
theorem header (v : ClassView.View) (b : ByteArray) (code : UInt8) (h : 7 < b.size)
    (license : code = b[7] ∨
      (!v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩) = true) :
    ∃ out, setClassOsAbi v b code = .ok out ∧
      ∀ i : Nat, out[i]? = if i = 7 then some code else b[i]? := by
  by_cases eq : code = b[7]
  · refine ⟨b, ?_, ?_⟩
    · simp [setClassOsAbi, getElem!_pos, h, eq]
      rfl
    · intro i
      split <;> simp_all
  · refine ⟨b.set! 7 code, ?_, assigned b code h⟩
    simp [setClassOsAbi, getElem!_pos, h, eq, ClassView.need, license.resolve_left eq]
    rfl

/-- The final publisher's startup pass is definitionally stationary on ELF32. -/
theorem finalStartup (src out : ByteArray) (page : Option Nat) (h : src[4]? = some 1) :
    ClassView.retainStartupTable src out page = .ok out := by
  simp [ClassView.retainStartupTable, h]
  rfl

end OsAbiCheck
