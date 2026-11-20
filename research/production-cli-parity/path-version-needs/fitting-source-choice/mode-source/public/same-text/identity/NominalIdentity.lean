import Already
import FileCommand
open Patchelf Patchelf.Elf ClassView Patchelf.CLI Patchelf.Research Patchelf.Research.FreshPath
namespace OriginalComparison.ForceCLI
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

structure Nominal (src text : ByteArray) where
  pe : ParsedElf
  roles : PathNameSource
  old : List ByteArray
  parsed : parse src = .ok pe
  see : pathNameSource src = .ok (some roles)
  names : commandSectionNames pe.elf = .ok ()
  kind : (pe.elf.header.objType != 2 && pe.elf.header.objType != 3) = false
  named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS) = false
  runs : Run.dynStrings pe.elf .runpath = .ok []
  rpaths : Run.dynStrings pe.elf .rpath = .ok old
  same : (old.getLast? != some text) = false
  skip : MappedPathSet.supported roles = false ∨ MappedPathSet.bounded roles = false

private theorem left (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local irreducible] flagRunActions FileTrailer.split MappedPathSet.cleanup parse pathNameSource validateBytes ProgramEditSource.ofInput commandSectionNames
set_option linter.unusedSimpArgs false in
theorem Nominal.ordinary (n : Nominal src text) (dest : String) (files : Array String) (dbg : Bool) :
    ordinaryPathOutput (args text dest files) (singleOptions dest dbg) src true = pure src := by
  let body := (FileTrailer.split src n.pe.elf).body
  have step := FreshPath.sameRpathAction (singleOptions dest dbg) rfl dest files body text n.pe
    n.named n.runs n.rpaths n.same
  change (flagRunActions (args text dest files) (singleOptions dest dbg) true).run (initialPathState body n.pe) = _ at step
  have restore : FileTrailer.restore src n.pe.elf (FileTrailer.split src n.pe.elf) body = .ok src := by
    unfold FileTrailer.restore
    simp only [body,beq_self_eq_true,↓reduceIte]; rfl
  have bound : ¬src.size > body.size + (src.size-body.size) := by omega
  have bound2 : ¬src.size > body.size + (src.size-(FileTrailer.split src n.pe.elf).body.size) := bound
  have cleaned := Fitting.ordinary_cleanup src src n.roles n.skip
  have clobber : (args text dest files).has "--no-clobber-old-sections" = false := rfl
  have renames : (args text dest files).renames.isEmpty = true := rfl
  have paths : (args text dest files).pathValue "--set-rpath" = some text := rfl
  rw [ordinaryPathOutput]
  simp only [n.parsed,Except.mapError,IO.ofExcept,left,n.names,n.kind,Bool.false_eq_true,
    if_false,clobber]
  change ((flagRunActions _ _ true).run (initialPathState body n.pe) >>= _) = _
  rw [step]
  simp only [left,initialPathState,ProgramEditSource.ofInput, restore,bound2,bound,↓reduceIte,
    paths,Option.getD_some,n.see,IO.ofExcept,cleaned,ite_self,renames,Bool.not_true,
    Bool.false_and,bne_self_eq_false]
  cases text.data.contains 0 <;> rfl
end OriginalComparison.ForceCLI
