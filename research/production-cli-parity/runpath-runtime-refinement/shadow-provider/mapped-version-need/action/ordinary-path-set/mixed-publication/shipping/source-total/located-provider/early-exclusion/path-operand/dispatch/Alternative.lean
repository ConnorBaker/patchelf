import Consumer
import Patchelf.Elf.PathRoleRequest
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
#eval show IO Unit from do
 let src ← IO.FS.readBinFile "6ffffefc.linked"
 for f in ["6ffffefc.linked","6ffffefc.linked.foo.so.out","upstream.out","alternative.out"] do
  let b ← IO.FS.readBinFile f
  let v ← IO.ofExcept (view b)
  let conv := fun (r : StringRefs) => r.toList.map (fun (k,n) => (k,String.fromUTF8! n))
  let action := [("libchoice.so".toUTF8,"foo.so".toUTF8)]
  IO.println (repr (f,((v.dynamicStrings b pathStringTag).map conv),((v.stringRoles b pathStringTag).map (List.map conv)),checkElected (←IO.ofExcept (elect src)) b action))
