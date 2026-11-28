import RenamePlacement
import Std.Data.HashMap
open ElfTheory
def main (args : List String) : IO Unit := do
 let [src,map,out,direction] := args | throw <| IO.userError "ORIGINAL MAP OUTPUT forward|reverse"
 let bytes ← IO.FS.readBinFile src
 let mut ns : Std.HashMap ByteArray ByteArray := ∅
 for row in (← IO.FS.readFile map).splitOn "\n" do
   if let [x,y] := row.splitOn " " then
     let (a,b) := if direction == "forward" then (x,y) else (y,x)
     ns := ns.insert a.toUTF8 b.toUTF8
 let rename := fun n => ns.getD n n
 let some result := RenamePlacement.edit? bytes rename | throw <| IO.userError "original pool assignment rejected"
 let some orig := FreshSpellings.original? bytes | throw <| IO.userError "original roots unavailable"
 let some final := FreshSpellings.original? result | throw <| IO.userError "final roots unavailable"
 unless (orig.map fun s => (s.symbol,if s.symbol then rename s.old else s.old)) ==
    (final.map fun s => (s.symbol,s.old)) do throw <| IO.userError "final roles differ"
 unless Editor.ResolutionNote.state bytes == Editor.ResolutionNote.state result do throw <| IO.userError "final notes differ"
 IO.FS.writeBinFile out result
 IO.println s!"source={bytes.size} final={result.size} roles={final.length}"
