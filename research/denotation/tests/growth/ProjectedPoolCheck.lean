import ElfTheory.CachedReplacement
open ElfTheory Editor.Header

def main (args : List String) : IO UInt32 := do
  let [source,dest,address,held] := args | return 2
  let src ← IO.FS.readBinFile source
  let some va := address.toNat? | return 2
  let some pos := held.toNat? | return 2
  let sub := fun n => if n == "libold.so".toUTF8 then "box".toUTF8 else n
  let op := VersionEdit.change sub
  let binding := fun members => TableReplacement.growWithMembership? src op [⟨pos,1⟩] some members
  if (binding [va]).isSome then return 3
  let result := CachedReplacement.edit? src sub
  unless binding [] == result && binding [va-2] == result do return 4
  let some out := result | return 1
  IO.FS.writeBinFile dest out
  return 0
