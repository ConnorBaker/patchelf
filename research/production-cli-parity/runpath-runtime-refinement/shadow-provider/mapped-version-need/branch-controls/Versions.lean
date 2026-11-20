import Patchelf.Elf.MappedVersym
open Patchelf.Elf Patchelf.Elf.ClassView
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let roles := do
      let v ← view src
      let ts ← MappedVersym.roles v src
      return ts.map (Option.map (fun (t : MappedVersym.Table) =>
        (t.pointer.pos,t.symbols.size,t.names.map (Option.map ByteArray.data),t.indices.data)))
    IO.println (repr ((System.FilePath.mk file).fileName,roles))
