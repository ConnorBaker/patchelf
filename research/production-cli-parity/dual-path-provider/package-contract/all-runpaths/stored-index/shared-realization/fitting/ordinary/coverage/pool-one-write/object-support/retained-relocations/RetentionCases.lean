import RetainedMove
open Patchelf Elf ClassView MappedPathSet PoolSource SingleSource NominalRelocations

def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "ELF input")
  let src ← IO.FS.readBinFile f
  let raw := "$ORIGIN/../lib".toUTF8
  let q ← IO.ofExcept (acquire src raw true)
  let out ← IO.ofExcept (Single.moveRawPool src q.s raw true)
  let before ← IO.ofExcept (initialObjects src)
  let after ← IO.ofExcept (initialObjects out)
  unless before == after && out != src do throw (IO.userError "fixture lacks agreed initial objects or actual change")
  let rr := retainRuntimeRelocations src out
  let rc := retainChanged src out
  let message ← match moveRetained src raw true with
    | .ok c => do
      unless out == image c.val.p src do throw (IO.userError "different candidate")
      IO.ofExcept rr; IO.ofExcept rc
      pure "source qualifies; actual move, relocation and object retention succeed"
    | .error why => do
      unless f=="strtab-alias" && why=="relocation records overlap a changed assignment" do
        throw (IO.userError why)
      unless (match rr,rc with | .error a,.error b => a=="path edit changes runtime relocations" && a==b
                               | _,_ => false) do throw (IO.userError "refusal disagrees with actual retention")
      pure "source refuses changed assignment; actual move and object retention succeed, relocation retention fails"
  IO.FS.writeBinFile (f++".out") out
  IO.println s!"{f}: {message}"
