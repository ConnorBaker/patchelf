import ProducedReference
open Patchelf.Elf Patchelf.CLI NixReference DirectFitting

def main (args : List String) : IO Unit := do
  let [source,request,obsolete,expected] := args | throw (IO.userError "SOURCE REQUEST OLD_HASH EXPECTED")
  let src ← IO.FS.readBinFile source
  let path ← IO.FS.readBinFile request
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let some q := readProduced {} src path e | throw (IO.userError "original source slot unavailable")
  let live := "nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb".toUTF8
  let _cert ← IO.ofExcept (slotResource src q.slot obsolete.toUTF8 live)
  let .bytes out ← IO.ofExcept ((replacePathRowsBytes {} src e path).mapError reprStr)
    | throw (IO.userError "ordinary replacement did not return bytes")
  let same := out == (← IO.FS.readBinFile expected)
  let old := query out obsolete.toUTF8
  let new := query out live
  IO.println s!"actual d18 source slot certified; obsolete={old}; live={new}; exact-fitting-output={same}"
  if old || !new || !same then throw (IO.userError "reference replay mismatch")
