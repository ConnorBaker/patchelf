import ObjectGuard
open Patchelf Elf ClassView CLI PoolAppend I386Object
def enrolledCase (orig : ByteArray) (tag : Nat) : Except String (List ObjectValue) := do
  let staged := orig.set! 7 3
  let o ← original staged "$ORIGIN/libs".toUTF8
  let q ← o.prepare tag 4096
  let observed ← q.observe o
  return (← enrolled orig o q observed).val

def main (args : List String) : IO Unit := do
  for name in args do
    let orig ← IO.FS.readBinFile name
    for tag in [15,29] do
      let staged := orig.set! 7 3
      let out ← IO.ofExcept (insertDynamicString staged "$ORIGIN/libs".toUTF8 tag false none 4096 false)
      let old ← IO.ofExcept (i386PathObjects orig)
      let fresh ← IO.ofExcept (i386PathObjects out)
      match enrolledCase orig tag with
      | .ok vs =>
        unless old==vs && vs==fresh && vs.length==4 && name != "object7" do throw (IO.userError "wrong agreement")
        IO.println (name,tag,vs.map fun ((tab,ord,file,n,mem) : ObjectValue) => (tab,ord,file.map ByteArray.toList,n,mem.map ByteArray.toList))
      | .error why =>
        unless name=="object7" && old != fresh && why=="selected object bytes change" do throw (IO.userError s!"unexpected refusal: {why}")
        IO.println (name,tag,why)
