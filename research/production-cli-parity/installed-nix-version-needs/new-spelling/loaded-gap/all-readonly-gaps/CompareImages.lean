import Patchelf.Elf.Parser
open Patchelf.Elf
deriving instance DecidableEq for DynEntry
deriving instance DecidableEq for Symbol
deriving instance DecidableEq for StringTable
deriving instance DecidableEq for SectionContent
deriving instance DecidableEq for Section
deriving instance DecidableEq for ElfIdent
deriving instance DecidableEq for ElfHeader
deriving instance DecidableEq for ProgramHeader
deriving instance DecidableEq for ElfFile

def main (args : List String) : IO Unit := do
  let [file,other,expected] := args | throw (IO.userError "FILE OTHER true|false")
  let a ← IO.FS.readBinFile file
  let b ← IO.FS.readBinFile other
  let x ← IO.ofExcept ((parseImage a).mapError reprStr)
  let y ← IO.ofExcept ((parseImage b).mapError reprStr)
  let px ← IO.ofExcept ((parse a).mapError reprStr)
  let py ← IO.ofExcept ((parse b).mapError reprStr)
  let same := decide (x = y)
  let parsed := decide (px.elf = py.elf)
  IO.println s!"parseImageEqual={same} parsedElfEqual={parsed} differentBytes={a != b}"
  unless same == parsed && toString same == expected && a != b do throw (IO.userError "mismatch")
