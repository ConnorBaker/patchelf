import LinkedDelivery
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow

def registeredSet (args : List String) : IO UInt32 := do
  let [source,dest,name,table,ordinal,address,byteMask,hash,requested] := args | return 2
  let t := table.toNat!
  let k := ordinal.toNat!
  let va := address.toNat!
  let mask := byteMask.toNat!.toUInt8
  let key := hash.toUTF8
  let spelling := name.toUTF8
  let fallback := fun src text => do
    return some (← LinkedName.certified src text key spelling va mask t k).val
  runFlags ["--set-rpath",requested,"--output",dest,source] true
    (fun _ => LinkedName.consumers va mask key t k spelling) (fun _ => some fallback)

#eval show IO Unit from do
  if let some inputs ← IO.getEnv "PATCHELF_REGISTERED_ARGS" then
    let code ← registeredSet (inputs.splitOn "\n")
    IO.println s!"runFlags exit {code}"
