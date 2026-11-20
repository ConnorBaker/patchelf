import DropOriginal
open Patchelf.Elf ResolutionCache.Phases
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some ⟨a,next,_⟩ := dropOriginal src pe | throw (IO.userError "ordinary cache drop unqualified")
    IO.println s!"{file} owner={a.n} sourcePrograms={pe.elf.phdrs.size} nextPrograms={next.elf.phdrs.size} nextSections={next.elf.sections.size} originalProgramReads={(pathProgramReads src pe.elf).size}"
