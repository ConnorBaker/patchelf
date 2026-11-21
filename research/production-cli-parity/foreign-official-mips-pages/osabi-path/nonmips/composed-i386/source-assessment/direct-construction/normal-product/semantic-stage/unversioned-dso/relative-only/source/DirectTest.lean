import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (files : List String) : IO Unit := do
  for f in files do
    let b ← IO.FS.readBinFile f
    for code in ([0,3] : List UInt8) do
      let v ← IO.ofExcept (view b)
      let st ← IO.ofExcept (setClassOsAbi v b code)
      for tag in [29,15] do
        match PoolAppend.Direct.construct st "$ORIGIN/libs".toUTF8 tag 4096 with
        | .ok out => IO.println (f,code,tag,out.val.size)
        | .error e => IO.println (f,code,tag,e)
