import Patchelf.Elf.BootstrapPrefix
import Patchelf.Elf.Validate
open Patchelf Patchelf.Elf ClassView BootstrapPrefix

def image (b : ByteArray) : Except String String := do
  let v ← view b
  let prog i := v.format.field b v.format.program (v.phBase i)
  let r := prog 1
  let z := prog 5
  let ls ← mainLayers v b
  let shown := fun a => match initialByte ls a with
    | .missing => "missing"
    | .zero => "zero"
    | .file i => s!"{i}={b[i]?}"
  return s!"valid={repr ((validateBytes b).mapError (·.message))}, RW={(r .offset,r .address,r .fileSize,r .memorySize)}, extra={(z .offset,z .address,z .fileSize,z .memorySize)}, layerCount={ls.length}, at60000={shown 0x60000}, at3ea30={shown 0x3ea30}, header80={shown 0x80}, bss408f4={shown 0x408f4}"

private def worlds (b : ByteArray) := do
  let v ← view b
  let p i := v.format.field b v.format.program (v.phBase i)
  let ws ← activeWorlds v p .both
  return ws.map fun (w : Nat × List (List LoadPages × Nat)) => (w.1,w.2.map fun (q : List LoadPages × Nat) =>
    (q.2,q.1.map fun (l : LoadPages) => (l.fileVA,l.fileBase,l.zeroVA,l.readable,l.hasFile)))

def main (args : List String) : IO Unit := do
  let [src,dst,watch] := args | throw (IO.userError "src dst watch")
  let b ← IO.FS.readBinFile src
  let some pkg := elect? b | throw (IO.userError "election")
  let pkg := {pkg with watched := watch.toNat?.toList}
  IO.println (← IO.ofExcept (image b))
  let out ← match insert b "$ORIGIN/../lib".toUTF8 pkg with
    | .ok out => pure (some out)
    | .error why => IO.println s!"declined={why}" *> pure none
  let some out := out | return
  IO.FS.writeBinFile dst out
  let prior ← IO.ofExcept (worlds b)
  let final ← IO.ofExcept (worlds out)
  IO.println s!"all-worlds-equal={prior == final}, before={prior.map Prod.fst}, after={final.map Prod.fst}"
  IO.println (← IO.ofExcept (image out))
