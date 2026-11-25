import ElfInput
open PackageBinding

private def requester : IO Unit := do
  let some file ← IO.getEnv "EXPORT_CLIENT" | throw (IO.userError "missing client")
  let some raw ← IO.getEnv "PRINTF_SLOT" | throw (IO.userError "missing slot")
  let some slot := raw.toNat? | throw (IO.userError "invalid slot")
  let b ← IO.FS.readBinFile file
  let p ← IO.ofExcept (ElfInput.read b ["printf".toUTF8])
  let (offer,offered) ← IO.ofExcept (ElfInput.offeringSlots b [slot])
  let dependencies ← IO.ofExcept (ElfInput.dependencies b)
  unless p == (← IO.ofExcept (ElfInput.readSlots b [slot])) && p == offered &&
      offer == (← IO.ofExcept (ElfInput.soname b)) && dependencies == (p.needed,p.runpath) do
    throw (IO.userError "package readers disagree")
  let rows := p.imports.map fun i => (i.owner,i.symbol,i.version)
  let text := String.fromUTF8!
  IO.println (repr (p.needed.map text,p.runpath.map text,rows.map (fun (o,s,v) => (text o,text s,text v)),
    p.strong.map (fun (o,v) => (text o,text v)),offer.map text))
#eval requester
