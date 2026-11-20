import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "ELF OUTPUT-PREFIX")
  let (f,roles) ← IO.ofExcept (runtimeRelocations (← IO.FS.readBinFile file))
  unless f.wide && !f.msb do throw (IO.userError "fixture expects ELF64LE")
  for row in roles do
    unless row.kind == 7 && (row.role==7 || row.role==23) do throw (IO.userError "unexpected role")
    IO.FS.writeBinFile (dest ++ toString row.role) row.records
    IO.println s!"role={row.role} kind={row.kind} entry={repr row.entrySize} relativeCount={repr row.relativeCount}"
