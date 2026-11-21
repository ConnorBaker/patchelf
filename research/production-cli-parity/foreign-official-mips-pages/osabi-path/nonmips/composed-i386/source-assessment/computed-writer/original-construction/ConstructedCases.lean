import Constructed
import HeaderStage
open Patchelf Elf ClassView StoredNeeded I386Construction
private def sample (src text : ByteArray) (tag page : Nat) (code : UInt8) : Except String ByteArray := do
  let h ← header src code
  let out ← constructed src h.staged text h.original tag page code
  pure out.val
#eval do
  let src ← IO.FS.readBinFile "/dev/shm/i386-prefix-integration/source.elf"
  for code in ([0,3] : List UInt8) do
    for tag in [15,29] do
      match sample src "$ORIGIN/libs".toUTF8 tag 4096 code with
      | .ok out =>
        let actual := do
          let v ← view src
          let staged ← Patchelf.CLI.setClassOsAbi v src code
          setClassPath staged "$ORIGIN/libs".toUTF8 (tag==15) none 4096 false
        IO.println (code,tag,out.size,out[7]?,(match actual with | .ok b => b==out | .error _ => false))
      | .error e => IO.println (code,tag,e)
  for page in [8192,33554432] do
    IO.println (page,(sample src "$ORIGIN/libs".toUTF8 29 page 3).map ByteArray.size)
  IO.println (sample src .empty 29 4096 3 |>.map ByteArray.size)
