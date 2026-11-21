import Patchelf.CLI.Flags
open Patchelf Elf CLI
def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let groups ← IO.ofExcept (i386Imports src)
    for (startup,use) in groups do
      let .inl xs := use | throw (IO.userError "expected unversioned imports")
      let #[(u,some name,cell)] := xs | throw (IO.userError "expected one named use")
      unless startup.isEmpty && u==(17,1,1) && name=="answer".toUTF8 && cell.size==16 do
        throw (IO.userError "changed relocation interpretation")
      IO.println (startup.length,u,name.data,cell.data)
