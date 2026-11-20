import CleanupSource
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.Research.FittingOuter

theorem restore_body (src out : ByteArray) (e : ElfFile) (parts : FileTrailer.Input)
    (full : parts.body = src) (clear : (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true) :
    FileTrailer.restore src e parts out = .ok out := by
  have agree : (out == src) = true → out = src := by
    cases out with | mk x => cases src with | mk y => exact fun h => congrArg ByteArray.mk (eq_of_beq h)
  unfold FileTrailer.restore
  simp only [full,clear,beq_self_eq_true,Bool.and_self,if_true]
  split
  · exact congrArg Except.ok (agree (by assumption)).symm
  · rfl

theorem valid_model (out : ByteArray) (p : ParsedElf) (parsed : parse out = .ok p)
    (valid : validateElfFile p.elf = .ok ()) : validateBytes out = .ok () := by
  simp [validateBytes,parsed,valid]

attribute [local irreducible] flagRunActions FileTrailer.split FileTrailer.restore MappedPathSet.cleanup parse pathNameSource validateBytes ProgramEditSource.ofInput commandSectionNames

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
set_option linter.unusedSimpArgs false in
theorem ordinary (a : FlagArgs) (opts : Options) (src : ByteArray) (pe : ParsedElf)
    (st : FlagFileState) (roles : PathNameSource)
    (parsed : parse src = .ok pe) (sections : commandSectionNames pe.elf = .ok ())
    (kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false)
    (clobber : a.has "--no-clobber-old-sections" = false) (renames : a.renames.isEmpty = true)
    (full : (FileTrailer.split src pe.elf).body = src)
    (clear : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true)
    (acted : (flagRunActions a opts true).run ⟨ProgramEditSource.ofInput src pe,none,none⟩ = pure ((),st))
    (notes : st.notes = none) (seen : pathNameSource src = .ok (some roles))
    (large : MappedPathSet.bounded roles = false) (p : ParsedElf)
    (target : parse st.bytes = .ok p) (model : validateElfFile p.elf = .ok ()) :
    ordinaryPathOutput a opts src true = pure st.bytes := by
  have restored := restore_body src st.bytes pe.elf _ full clear
  have cleaned := Patchelf.Research.Fitting.ordinary_cleanup src st.bytes roles (Or.inr large)
  have valid := valid_model st.bytes p target model
  rw [ordinaryPathOutput]
  simp only [parsed,Except.mapError,IO.ofExcept,leftIO]
  simp only [sections, IO.ofExcept,leftIO,kind,Bool.false_eq_true,if_false]
  simp only [clobber,Bool.false_eq_true,
    if_false,full,acted,restored,IO.ofExcept,leftIO,seen,cleaned,ite_self,
    renames,Bool.not_true,Bool.false_and,notes,valid,Bool.true_eq,if_true]
/-- Every executable check uses the original input or its proposed typed ELF model. -/
structure Source (src : ByteArray) (pe : ParsedElf) (model : ElfFile) : Prop where
  sections : commandSectionNames pe.elf = .ok ()
  kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false
  full : (FileTrailer.split src pe.elf).body = src
  holes : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true
  roles : ∃ r, pathNameSource src = .ok (some r) ∧ MappedPathSet.bounded r = false
  valid : validateElfFile model = .ok ()

def source (src : ByteArray) (pe : ParsedElf) (model : ElfFile) : Except String (PLift (Source src pe model)) := do
  match h : commandSectionNames pe.elf with
  | .error e => throw e
  | .ok () =>
    let parts := FileTrailer.split src pe.elf
    if shape : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false ∧
        parts.body = src ∧ (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true then
      match read : pathNameSource src with
      | .ok (some r) =>
        if size : MappedPathSet.bounded r = false then
          match valid : validateElfFile model with
          | .ok () => return ⟨⟨h,shape.1,shape.2.1,shape.2.2,⟨r,read,size⟩,valid⟩⟩
          | .error e => throw e.message
        else throw "bounded cleanup role"
      | _ => throw "missing source role"
    else throw "source type, body or nonzero trailer holes"

theorem ordinary_source (a : FlagArgs) (opts : Options) (src : ByteArray) (pe next : ParsedElf)
    (model : ElfFile) (s : Source src pe model) (parsed : parse src = .ok pe)
    (clobber : a.has "--no-clobber-old-sections" = false) (renames : a.renames.isEmpty = true)
    (st : FlagFileState)
    (acted : (flagRunActions a opts true).run ⟨ProgramEditSource.ofInput src pe,none,none⟩ = pure ((),st))
    (notes : st.notes = none) (reopened : parse st.bytes = .ok next) (ident : next.elf = model) :
    ordinaryPathOutput a opts src true = pure st.bytes := by
  obtain ⟨r,seen,large⟩ := s.roles
  exact ordinary a opts src pe st r parsed s.sections s.kind clobber renames s.full s.holes
    acted notes seen large next reopened (ident ▸ s.valid)
end Patchelf.Research.FittingOuter
#print axioms Patchelf.Research.FittingOuter.ordinary_source
