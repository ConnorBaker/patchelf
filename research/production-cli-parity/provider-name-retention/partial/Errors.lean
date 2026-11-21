import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView NeededReplacement
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    let v ← IO.ofExcept (view b)
    IO.println (repr (f,(v.stringRoles b pathStringTag).toOption.isSome,
      (v.stringRoles b pathStringTag).toOption.isNone))
    IO.println (repr ((fun _ => ()) <$> v.stringRoles b pathStringTag,
      (fun roles => roles.map (Array.map (fun (k,n) => (k,n.map (fun (b : ByteArray) => b.data.toList))))) <$> providerRows b v))
