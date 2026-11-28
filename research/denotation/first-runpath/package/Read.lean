import ElfInput

open PackageBinding

def main (args : List String) : IO Unit := do
  let [src,out,address,oldPath,newPath] := args | throw (IO.userError "expected original, output, GOT address and paths")
  let some slot := address.toNat? | throw (IO.userError "invalid GOT address")
  let read := fun file => do IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile file) [slot])
  let p ← read src
  let expected := if oldPath.isEmpty then [] else [oldPath.toUTF8]
  unless p.path == ⟨expected,oldPath.isEmpty⟩ && p.imports == [⟨"libPz.so".toUTF8,"uncompress2".toUTF8,"ZLIB_1.2.9".toUTF8,false⟩] do
    throw (IO.userError "unexpected source paths or import")
  unless (← read out) == setRunpath [newPath.toUTF8] p do
    throw (IO.userError "emitted package differs from requested action")
