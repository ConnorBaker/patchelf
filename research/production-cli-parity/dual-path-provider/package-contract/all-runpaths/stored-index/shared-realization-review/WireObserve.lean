import TagWire
import Retained
import Count
import Decode

open Patchelf.Elf ClassView StoredNeeded PackageRpath

def status {α : Type} (v : Except String α) := match v with
  | .ok _ => "ok"
  | .error e => e

def main (args : List String) : IO Unit := do
  let [srcPath, spelling] := args | throw <| IO.userError "expected file and spelling"
  let src ← IO.FS.readBinFile srcPath
  let w := spelling.toUTF8
  let ((),trace) ← IO.ofExcept ((noRuntimeCache src.size).run src)
  let out ← IO.ofExcept (Stored.construct src w trace)
  let ((),after) ← IO.ofExcept ((noRuntimeCache out.val.size).run out.val)
  let ⟨(),m,l,r⟩ ← IO.ofExcept (Action.original src)
  let t ← IO.ofExcept (Action.construct src w)
  IO.println s!"equal={m == l} keepTrace={after == trace} licensed={decide (Licensed src (Action.tagWords r.head r.rows) trace)} srcValid={repr (validateBytes src)} tagValid={repr (validateBytes t.val)} storedValid={repr (validateBytes out.val)} tagWire={status (Wire.fromOriginal src w)} storedWire={status (Wire.fromStored src w trace)}"
#print axioms PackageRpath.Wire.validatedOriginal
#print axioms PackageRpath.Wire.validatedStored
#print axioms PackageRpath.Action.fromOriginalWithReads
#print axioms PackageRpath.Stored.Effect.replay
