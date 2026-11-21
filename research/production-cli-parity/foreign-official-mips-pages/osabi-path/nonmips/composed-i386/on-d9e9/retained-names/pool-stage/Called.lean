import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

def main (args : List String) : IO UInt32 := do
  let [file,target,expected] := args | return 2
  let src ← IO.FS.readBinFile file
  let some code := target.toNat? | return 2
  let r : Except String (List (Nat × Nat × List Nat)) := do
    let staged ← setClassOsAbi (← ClassView.view src) src code.toUInt8
    let orig ← i386Pools src
    let next ← i386Pools staged
    return (orig.zip next).map fun (entry : ByteArray × ByteArray) =>
      let (a,b) := entry
      (a.size,b.size,(List.range a.size).filter fun i => a[i]? != b[i]?)
  let .ok stats := r | return 1
  IO.println (repr stats)
  return if (stats.all fun (x,y,d) => x==y && d.isEmpty) == (expected=="equal") then 0 else 1
