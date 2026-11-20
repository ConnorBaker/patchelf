import Patchelf.Elf.MipsRuntime

namespace Patchelf.Research.NeededPublic
open Elf ClassView

def NonMips (src : ByteArray) : Prop :=
  let f := Format.mk false (src[5]? == some 2)
  f.field src f.header 0 .machine ≠ 8

theorem identify_msb (identified : identify src = .ok f) :
    f.msb = (src[5]? == some 2) := by
  simp only [identify,Bind.bind,Except.bind,pure,Except.pure] at identified
  split at identified <;> try contradiction
  split at identified <;> try contradiction
  split at identified <;> try contradiction
  split at identified <;> try contradiction
  cases identified
  simp_all

theorem nonMips_of_i386 {v : View} (identified : identify src = .ok v.format)
    (profile : v.linuxI386 src = true) : NonMips src := by
  have bits := profile
  simp only [View.linuxI386,Bool.and_eq_true] at bits
  have narrow : v.format.wide = false := by simpa using bits.1.1.1
  have little : v.format.msb = false := by simpa using bits.1.1.2
  have machine : v.format.field src v.format.header 0 .machine = 3 := by simpa using bits.1.2
  have order := identify_msb identified
  dsimp only [NonMips]
  have form : Format.mk false (src[5]? == some 2) = v.format := by
    cases fmt : v.format with
    | mk wide msb => simp_all
  rw [form,machine]
  decide

theorem retain_nonMips (source : NonMips src) (dst : ByteArray) (action) :
    retainMipsRoles src dst action = .ok () := by
  have no : ((Format.mk false (src[5]? == some 2)).field src
        (Format.mk false (src[5]? == some 2)).header 0 .machine == 8) = false := by
    simpa only [beq_eq_false_iff_ne] using source
  simp [retainMipsRoles,no,Bind.bind,Except.bind,pure,Except.pure]

theorem i386_of_pages {v : View} (pages : v.i386Pages src = some layers) :
    v.linuxI386 src = true := by
  cases h : v.linuxI386 src with
  | false =>
    simp [View.i386Pages,h,guard] at pages
    change (none : Option (List LoadPages)) = some layers at pages
    cases pages
  | true => rfl

end Patchelf.Research.NeededPublic
