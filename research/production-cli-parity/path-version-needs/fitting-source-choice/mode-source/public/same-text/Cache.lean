import ForceActionSource
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView Patchelf.Research.FreshPath
def main (args : List String) : IO Unit := do
  let req :: files := args | throw (IO.userError "request and ELF files required")
  let text ← IO.FS.readBinFile req
  for file in files do
    let src ← IO.FS.readBinFile file
    let .ok pe := parse src | throw (IO.userError "parse")
    let .ok v := view src | throw (IO.userError "view")
    let notes ← IO.ofExcept (v.runtimeCacheNotes src)
    let paths := fun k => ((Run.dynStrings pe.elf k).map fun ns => ns.map (· == text))
    IO.println (repr (file,paths .rpath,paths .runpath,
      notes.map (fun x => (x.segment,x.descriptor,hash (x.descriptor.bytes src))),
      (changedAction src text pe).isOk))
