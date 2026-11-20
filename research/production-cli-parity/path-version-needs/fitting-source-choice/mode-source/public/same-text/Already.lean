import ForceActionSource
open Patchelf.Elf Patchelf.CLI
namespace Patchelf.Research.FreshPath

/-- The nominal action is an identity when it already reads exactly RPATH.
The enclosing file command independently elects the runtime rows afterward. -/
theorem sameRpathAction (opts : Options) (force : opts.forceRpath = true)
    (dest : String) (files : Array String) (src text : ByteArray) (pe : ParsedElf)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (runs : Run.dynStrings pe.elf .runpath = .ok [])
    (rpaths : Run.dynStrings pe.elf .rpath = .ok old)
    (same : (old.getLast? != some text) = false) :
    (flagRunActions {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text)], files := files} opts true).run
      (initialPathState src pe) = pure ((),initialPathState src pe) := by
  rw [dispatch_when opts dest files src text pe named runs rpaths]
  simp only [List.getLast?_nil,Option.orElse_none,force,Option.isSome_none,
    same,Bool.false_eq_true,↓reduceIte,Bool.and_false,Bool.false_or]
  rfl

#print axioms sameRpathAction
end Patchelf.Research.FreshPath
