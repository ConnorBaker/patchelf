import TypedWitness
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI NixReference Patchelf.Research.FittingSlot

def main (args : List String) : IO Unit := do
  let [path,request,keyText,expected] := args | throw (IO.userError "SOURCE REQUEST OBSOLETE_HASH EXPECTED")
  let src ← IO.FS.readBinFile path
  let text ← IO.FS.readBinFile request
  let key := keyText.toUTF8
  if key.size != 32 then throw (IO.userError "obsolete reference must contain32bytes")
  let live := "nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb".toUTF8
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let opts : Options := {}
  let _cert ← IO.ofExcept (cleanupResource src text e opts key live)
  let .bytes out ← IO.ofExcept ((replacePathRowsBytes opts src e text).mapError reprStr)
    | throw (IO.userError "typed operation returned an unencoded ELF")
  let same := out == (← IO.FS.readBinFile expected)
  let gone := query out key
  let retained := query out live
  IO.println s!"actual original typed cleanup certified; obsolete={gone}; live={retained}; exact-fitting-output={same}"
  if gone || !retained || !same then throw (IO.userError "typed finite witness mismatch")
