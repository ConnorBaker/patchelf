import PureMode
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand
set_option linter.unusedSimpArgs false
private theorem bind_ok {q : Except String α} {k : α → Except String β}
    (h : (q >>= k) = .ok o) : ∃ x, q=.ok x ∧ k x=.ok o := by
  cases q with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,h⟩
private theorem pass {cond : Prop} [Decidable cond] {k : PUnit → Except String α} {e : String}
    (ok : (if cond then pure () >>= k else throw e >>= k)=.ok o) : k ()=.ok o := by
  split at ok <;> first | exact ok | contradiction
private theorem formatOfView (h : viewTables hdr size program sectionRow=.ok v) : identify hdr=.ok v.format := by
  unfold viewTables at h
  obtain ⟨f,id,h⟩ := bind_ok h
  iterate 8 (replace h := pass h)
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact id
private theorem format_mips (seen : view src=.ok v) (mips : linuxMips32 src=true) :
 v.format = Format.mk false (src[5]? == some 2) := by
 have id := formatOfView seen
 have cls : src[4]?=some 1 := by
  simp only [linuxMips32,Bool.and_eq_true,beq_iff_eq] at mips
  exact mips.1.1
 unfold identify at id
 simp only [cls] at id
 split at id <;> simp_all [bind,Except.bind,pure,Except.pure,throw]
 split at id <;> simp_all [bind,Except.bind,pure,Except.pure,throw]
 split at id <;> simp_all [bind,Except.bind,pure,Except.pure,throw]

theorem not_i386 (seen : view src=.ok v) (mips : linuxMips32 src=true) : v.linuxI386 src=false := by
 have fmt := format_mips seen mips
 have machine : (Format.mk false (src[5]? == some 2)).field src (Format.mk false (src[5]? == some 2)).header 0 .machine = 8 := by
  have h := mips
  simp only [linuxMips32,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2
 simp [View.linuxI386,fmt,machine]

theorem ordinary_not_mips (a : FlagArgs) (seen : view src=.ok v) (mips : linuxMips32 src=true) :
 ordinaryI386Set a src=false := by simp [ordinaryI386Set,seen,Except.toOption,Option.any,not_i386 seen mips]
theorem ordinary_mips (a : FlagArgs) (mips : linuxMips32 src=true) : ordinaryI386Set a src=false := by
 cases seen : view src with
 | error e => simp [ordinaryI386Set,seen,Except.toOption,Option.any]
 | ok v => exact ordinary_not_mips a seen mips
end ModeCommand
#print axioms ModeCommand.ordinary_not_mips
