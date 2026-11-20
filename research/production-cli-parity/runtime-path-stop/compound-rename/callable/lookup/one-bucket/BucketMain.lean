import CommonBucket
import Patchelf.Elf.Schemas
open CallableLookup CommonBucket Patchelf.Elf ClassView

/-- Follow the active dynamic hash tag, including the mapped phdr origin. -/
def selectedWire (file : ByteArray) : Except String ByteArray := do
  let some roles ← pathNameSource file | throw "missing ELF64 name roles"
  let [(4096, r :: _)] := roles.worlds.filter (·.1 == 4096) | throw "missing 4 KiB role"
  let addr ← dynamicValue r.rows 0x6ffffef5 "ambiguous GNU hash" "missing GNU hash"
  roles.view.runtimeBytes (some r.layers) file addr 32

def main (args : List String) : IO Unit := do
  let [oldA, oldB, rename, outA, outB] := args
    | throw <| IO.userError "expected two original views, a requested rename, and two witness views"
  let readView := fun path => do IO.ofExcept (capture (← IO.FS.readBinFile path))
  let a ← readView oldA
  let b := {(← readView oldB) with name := rename.toUTF8}
  let some word := choose a b | IO.println "incompatible"; return
  let bytes := (table word).write
  for (path, role) in [(outA, a), (outB, b)] do
    let file ← IO.FS.readBinFile path
    let actual ← IO.ofExcept (capture file)
    let observed ← IO.ofExcept (selectedWire file)
    unless bytes == observed && equivalent (view word role) actual do
      throw <| IO.userError "requested exports or actual DT_GNU_HASH bytes disagree"
  IO.println s!"{word.toNat} {bytes.size} bytes; both elected tables and all queries agree"
