import MixedImports
import Patchelf.CLI.PathOccurrences
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [file,text,output] := args | throw <| IO.userError "source stored-text output"
  let src ← IO.FS.readBinFile file
  let out : Except String _ := do
    let some s ← pathNameSource src | throw "no path source"
    let p ← MappedPathSet.prepare src s 29 true text.isEmpty
    let some (_,ws) ← planPathIndices p.format src text.toUTF8 p.sites (fun _ => true) p.fixed p.reads
      | throw "no stored spelling"
    let mut count := 0
    let mut roles := 0
    let mut defs := 0
    for (_,rs) in s.worlds do
      for r in rs do
        let _ ← VersionSupport.qualifyMixed src ws s.view r
        defs := defs+(← localIndices src s.view r).length
        roles := roles+1
        count := count+r.uses.size
    let target := StoredNeeded.emit src ws
    let some t ← pathNameSource target | throw "not a target role"
    let old ← atSource src s
    let fresh ← atSource target t
    let x ← importsAt src s old
    let y ← importsAt target t fresh
    let actual ← MappedPathSet.stored src s 29 text.toUTF8
    let _ ← Patchelf.CLI.PathOccurrences.check src s text.toUTF8 false actual
    return ((roles,defs,count,ws.length,target != src,x == y,actual == target),actual)
  match out with
  | .error e => throw (IO.userError e)
  | .ok (facts,dst) => do
    IO.println (repr facts)
    IO.FS.writeBinFile output dst
