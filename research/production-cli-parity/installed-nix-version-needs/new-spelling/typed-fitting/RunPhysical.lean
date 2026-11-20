import PhysicalSlot
open Patchelf.Elf Patchelf.Research.FittingSlot
def main (args : List String) : IO Unit := do
  let [path,req] := args | throw (IO.userError "source request")
  let b ← IO.FS.readBinFile path
  let text ← IO.FS.readBinFile req
  let e := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let some a := original b text e false | throw (IO.userError "original outside fitting family")
  let some _ := physical a | throw (IO.userError "physical original outside fitting family")
  IO.println s!"accepted pool={a.pool} dynamic={a.dyn} old=[{a.start},{a.stop}] text={text.size}"
