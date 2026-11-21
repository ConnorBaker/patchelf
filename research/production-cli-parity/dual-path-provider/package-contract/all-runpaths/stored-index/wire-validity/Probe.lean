import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let dl := args[0]!.toNat!
  let sl := args[1]!.toNat!
  for f in args.drop 2 do
    let b ← IO.FS.readBinFile f
    let .ok e := parseImage b | throw (IO.userError "image")
    IO.println s!"{f} named={repr (e.dynstr.map fun ds => ds.bytes.size)} default={repr (validateBytes b)} linked={repr (validateBytesAtPools b dl sl)}"
