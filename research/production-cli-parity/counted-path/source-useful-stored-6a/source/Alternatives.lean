import Public
open Patchelf.Elf ClassView MappedPathSet CountedStored
def main (args : List String) : IO Unit := do
  let [input,operand,outDir] := args | throw <| IO.userError "source operand outdir"
  let src ← IO.FS.readBinFile input
  let raw ← IO.FS.readBinFile operand
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "inactive"
  for force in [false,true] do
    for (name,ord) in [("error",.error "no ordinary"),("identity",.ok src),("alternate",moveRawPool src s raw force)] do
      let out ← IO.ofExcept <| chooseRawSet src (some s) raw force ord
      let p := outDir++"/"++name++"-"++toString force++".so"
      IO.FS.writeBinFile p out
      let re ← IO.FS.readBinFile p
      let some t ← IO.ofExcept (pathNameSource re) | throw <| IO.userError "emitted source"
      IO.println s!"{name} force={force} changed={re != src} linked={t.linked.all (linkedStored raw)} meaning={normalize t.meaning == someMeaning s.meaning (visible raw) force} policies={policies t==policies s}"
