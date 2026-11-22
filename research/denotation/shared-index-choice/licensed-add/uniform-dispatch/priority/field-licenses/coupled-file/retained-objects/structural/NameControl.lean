import ProjectedNames
import PrefixOriginal
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded CoupledSupport EarlierRoot
def main (args : List String) : IO Unit := do
  let [path,changed] := args | throw (IO.userError "original, proposal")
  let src ← IO.FS.readBinFile path
  let out ← IO.FS.readBinFile changed
  let h := fun refs : PathStrings => (observePathRole refs).retained ++ #[(29,some "$ORIGIN:x".toUTF8)]
  let results : Except String _ := do
    let some s ← pathNameSource src | throw "missing original names"
    let some t ← pathNameSource out | throw "missing proposal names"
    let pe ← (parse src).mapError parseErrorMessage
    let tab ← t.view.section out ".dynsym"
    let pool ← t.view.section out ".dynstr"
    let keyed := (OrdinaryNames.checkEntry s none 0 t.view.format (tab.file.bytes out) (pool.file.bytes out)).isOk
    return (keyed, (normalize t.meaning).linked == (mapStrings h s.meaning).linked,
      t.meaning.symbols==s.meaning.symbols, policies t==policies s, (validateBytes out).isOk,
      checkAppendReady src out pe.elf s (fun _ => "$ORIGIN:x".toUTF8) "$ORIGIN:x".toUTF8)
  IO.println (repr results)
