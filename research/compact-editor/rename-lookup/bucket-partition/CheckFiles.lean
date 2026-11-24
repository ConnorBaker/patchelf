import Ranks
import Editor.SymbolRename
open Editor Bounds

private def checkTables (src : ByteArray) (names : Array ByteArray) : Except String (List String) := do
  let (_,_,_,tables) ← Dynamic.symbolOwners src
  let f := Header.format src
  tables.mapM fun h => do
    let raw := h.file.bytes src
    if h.kind != 5 then
      let (k,first,n,_,old) ← dimensions f raw
      if old.all (· == 0) then return "gnu-empty"
      unless first > 0 && first < names.size && names.size < 2^32 &&
          16+f.width*n+4*(k+names.size-first) ≤ raw.size do throw "source GNU suffix"
      let hs := (names.extract first names.size).map SymbolHash.gnuHash
      unless schedule hs first k (k.log2+1) do throw "bucket policies differ"
      return s!"gnu-{k}"
    let (k,links,ordinals) ← order f raw names
    unless earlier names k links ordinals == grouped names k links ordinals do throw "SysV heads/chains differ"
    unless oldRanks names ordinals == newRanks names ordinals do throw "SysV equal-name rank differs"
    return s!"sysv-{k}"

private def inspect (src out : ByteArray) (before after : ByteArray) : Except String (List (List String)) := do
  let names := (← SymbolRename.read src).names
  let labels := ({} : SymbolRename.NameMap).insert before after
  let desired := names.map (fun n => labels.getD n n)
  let mid ← Dynamic.edit src (SymbolRename.request labels) none
  let fresh := (← SymbolRename.read out).names
  unless fresh == desired do throw "final symbols differ"
  return [←checkTables src names, ←checkTables mid desired, ←checkTables out fresh]

def main (args : List String) : IO Unit := do
  let [input, output, old, new] := args | throw (IO.userError "INPUT OUTPUT OLD NEW")
  unless !schedule #[0,1,0] 0 2 2 && schedule #[0,1,0] 1 2 2 do
    throw (IO.userError "GNU zero-sentinel boundary")
  let ns := #["".toUTF8,"x".toUTF8,"x".toUTF8]
  let same := fun o => earlier ns 1 #[0,0,0] o == grouped ns 1 #[0,0,0] o
  unless !same #[1,2,1] && same #[2,1] do throw (IO.userError "SysV repeated-ordinal boundary")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  let checks ← IO.ofExcept (inspect src out old.toUTF8 new.toUTF8)
  IO.println checks
