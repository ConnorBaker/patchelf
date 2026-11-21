import UsefulAdd
import ReissuePublic
open Patchelf Elf CLI ClassView OrderedAdd AcceptedAdd
def main (args : List String) : IO Unit := do
  let [file,dir] := args | throw (IO.userError "input and output directories")
  let src ← IO.FS.readBinFile file
  let raw := ByteArray.mk #[255,110]
  let foo := "libfoo.so".toUTF8
  let one ← IO.ofExcept (fromOriginal src raw)
  let pair ← IO.ofExcept (fromPair src raw foo)
  let more ← IO.ofExcept (Reissue.publish one.val raw)
  for (key,b) in [("one",one.val),("pair",pair.val),("repeat",more.val)] do
    let path := dir++"/counted-"++key
    IO.FS.writeBinFile path b
    let roles ← IO.ofExcept ((← IO.ofExcept (view b)).stringRoles b pathStringTag)
    unless roles.length==3 && roles.all (fun r => (r.filter (·.1==1)).any (·.2==raw)) do
      throw (IO.userError "lost original byte spelling")
    IO.println s!"{key}: {b.size} bytes, {roles.length} roles"
