import SourceCacheModel
open Patchelf.Elf Patchelf.Research.NeededPublic.CacheProjection
deriving instance DecidableEq for DynEntry, Symbol, StringTable, SectionContent, Section
deriving instance DecidableEq for ElfIdent, ElfHeader, ProgramHeader, ElfFile

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some i := pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8 | throw <| IO.userError "missing cache"
    let some note := pe.elf.sections[i]? | throw <| IO.userError "missing cache row"
    let model := project pe.elf i note
    IO.println s!"original {pe.elf.phdrs.size}/{pe.elf.sections.size}, model {model.phdrs.size}/{model.sections.size}, IsValid={decide model.IsValid}, validateElfFile={(validateElfFile model).isOk}"
    let dropped ← IO.ofExcept (ResolutionCache.remove src pe.elf)
    match parse dropped with
    | .error err => IO.println s!"actual postdrop parse {repr err}"
    | .ok result =>
      unless result.elf = model do throw <| IO.userError "parsed model fields differ"
      IO.println "complete production parsed ElfFile equals source-predicted ElfFile"
