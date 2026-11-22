import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView

def main (args : List String) : IO Unit := do
  let [original,proposal,destination,policy] := args | throw (IO.userError "src proposed destination default|no-clobber")
  let b ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile proposal
  let flag := (policy == "no-clobber")
  let a : FlagArgs := {values := [("--set-rpath",.inr "/x".toUTF8),("--output",.inr destination.toUTF8)], flags := if flag then ["--no-clobber-old-sections"] else []}
  let opts : Options := { outputPath := some destination }
  let d ← IO.ofExcept (InitialLoadTail.fromImage b)
  IO.println s!"viewDemand={repr ((view out).bind (InitialLoadTail.retain d · out))}"
  IO.println s!"os={repr (do return (← osPathPayloads b)==(← osPathPayloads out))}"
  IO.println s!"validate={repr (validateBytes out).isOk}"
  let result := pathOrNeededBytes a opts b out
  IO.println s!"prepare={repr (result.map fun (f,_) => f==out)}"
  let r ← IO.ofExcept result
  commitPrepared a opts original b r
