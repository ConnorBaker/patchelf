import Patchelf.Main
open Patchelf Elf CLI ClassView
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "client"
  let v ← IO.ofExcept (view src)
  for name in ["compact","sparse","upstream","mirror","gnu-only","sysv-only"] do
    let b ← IO.FS.readBinFile name
    let t ← IO.ofExcept (view b)
    let expected := (← IO.ofExcept (v.stringRoles src pathStringTag)).map (addedDynamicStrings ["libfoo.so".toUTF8])
    IO.println s!"{name}: roles={repr ((t.stringRoles b pathStringTag).map (· == expected))} imports={repr (do pure ((← i386Imports src) == (← i386Imports b)) : Except String Bool)} relocs={repr (retainRuntimeRelocations src b)} objects={repr (do pure ((← i386PathObjects src) == (← i386PathObjects b)) : Except String Bool)}"
