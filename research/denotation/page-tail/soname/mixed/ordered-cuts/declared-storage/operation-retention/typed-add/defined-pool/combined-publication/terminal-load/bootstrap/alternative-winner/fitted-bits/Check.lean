import Fitted
open Patchelf Elf ClassView CLI

def main (args : List String) : IO UInt32 := do
  let [srcFile,proposal,mode,m,c,dest] := args | throw (IO.userError "source candidate mode assignment enrollment destination")
  let input ← IO.FS.readBinFile srcFile
  let base ← IO.FS.readBinFile proposal
  let mask := m.toNat!.toUInt8
  let keep := c.toNat!.toUInt8
  let raw := "x".toUTF8
  let a : FlagArgs := {values := [("--set-rpath",.inr raw),("--output",.inl dest)], files := #[srcFile]}
  let opts : Options := {outputPath := some dest, consumers := contexts keep}
  if mode=="preferred" then
    let out ← preferredPathOutput a opts input
    IO.println s!"preferred size={out.size} exact={out==base}"
    return 0
  let out ← if mode=="mask" then IO.ofExcept (fitted input base raw mask) else pure base
  let valid := validateBytes out
  IO.println s!"structural={valid.isOk} sourceRole={repr (meaningAt input)} emittedRole={repr (meaningAt out)}"
  IO.println s!"sourceSite={repr (operandSite input)} outSite={repr (operandSite out)} observed={(← IO.ofExcept (entryByte out))}"
  let ready ← IO.ofExcept (pathOrNeededBytes a opts input out)
  IO.println s!"preparedExact={ready.1==out} warningIsProposal={ready.2.any (·==out)}"
  commitPrepared a opts srcFile input ready
  IO.println s!"writtenExact={(← IO.FS.readBinFile dest)==out}"
  return 0
