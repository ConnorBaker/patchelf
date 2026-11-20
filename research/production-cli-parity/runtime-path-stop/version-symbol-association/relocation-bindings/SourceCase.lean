import ImportResource
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [file,text] := args | throw <| IO.userError "source stored-text"
  let src ← IO.FS.readBinFile file
  let out : Except String _ := do
    let some s ← pathNameSource src | throw "no path source"
    let p ← MappedPathSet.prepare src s 29 true text.isEmpty
    let some (_,ws) ← planPathIndices p.format src text.toUTF8 p.sites (fun _ => true) p.fixed p.reads
      | throw "no stored spelling"
    let mut count := 0
    let mut roles := 0
    for (_,rs) in s.worlds do
      for r in rs do
        let _ ← VersionSupport.qualifyImports src ws s.view r
        roles := roles+1
        count := count+r.uses.size
    let target := StoredNeeded.emit src ws
    let some t ← pathNameSource target | throw "not a target role"
    let old ← atSource src s
    let fresh ← atSource target t
    let x ← importsAt src s old
    let y ← importsAt target t fresh
    return (roles,count,ws.length,target != src,x == y)
  IO.println (repr out)
