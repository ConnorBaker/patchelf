import Patchelf.CLI.PathOccurrences
open Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source,dest,path] := args | throw (IO.userError "expected source dest path")
  let original ← IO.FS.readBinFile source
  let result ← IO.FS.readBinFile dest
  let some before ← IO.ofExcept (pathNameSource original) | throw (IO.userError "not acquired")
  let some after ← IO.ofExcept (pathNameSource result) | throw (IO.userError "not acquired")
  let checked := PathOccurrences.check original before path.toUTF8 false result
  let counts := before.meaning.symbols.2.map fun (page,roles) => (page,roles.map (fun (ds : DeclaredSymbolNames) => ds.map Array.size))
  IO.println s!"changed={original != result} path_and_retained_meaning={checked.isOk} linked_symbols={before.symbols.map Array.size} mapped_symbol_bounds={repr counts} linked_roles={before.linked.size} policy={MappedPathSet.policies before == MappedPathSet.policies after}"
