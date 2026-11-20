import NominalIdentity
import LiteralPublication
open Patchelf Patchelf.Elf ClassView Patchelf.CLI Patchelf.Research.FreshPath
namespace OriginalComparison.ForceCLI
def nominal (src text : ByteArray) : Except String (Nominal src text) := do
  match h₀ : parse src, hs : pathNameSource src with
  | .ok pe, .ok (some s) =>
    match hp : Run.dynStrings pe.elf .rpath with
    | .ok old =>
      if h : (commandSectionNames pe.elf).isOk ∧ (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false ∧
        ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS) = false ∧
        (Run.dynStrings pe.elf .runpath).toOption = some [] ∧ (old.getLast? != some text) = false ∧
        (MappedPathSet.supported s = false ∨ MappedPathSet.bounded s = false) then
        have names : commandSectionNames pe.elf = .ok () := by
          cases hx : commandSectionNames pe.elf <;> simp_all [Except.isOk,Except.toBool]
        have runs : Run.dynStrings pe.elf .runpath = .ok [] := by
          cases hx : Run.dynStrings pe.elf .runpath <;> simp_all [Except.toOption]
        return ⟨pe,s,old,h₀,hs,names,h.2.1,h.2.2.1,runs,hp,h.2.2.2.2.1,h.2.2.2.2.2⟩
      else throw "original nominal RPATH or ordinary cleanup profile differs"
    | _ => throw "original RPATH strings"
  | _, _ => throw "original parse or role reader"
end OriginalComparison.ForceCLI
