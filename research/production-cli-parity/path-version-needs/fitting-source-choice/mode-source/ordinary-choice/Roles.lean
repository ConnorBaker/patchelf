import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
 for f in args do
  let src ← IO.FS.readBinFile f
  let .ok (some s) := pathNameSource src | throw (IO.userError "no roles")
  let showRole (r : PathNameRole) := r.strings.toList.map fun (tag,text) => (tag,text.bind String.fromUTF8?)
  IO.println (repr (s.linked.map showRole, s.worlds.map fun (p,rs) => (p,rs.map showRole)))
