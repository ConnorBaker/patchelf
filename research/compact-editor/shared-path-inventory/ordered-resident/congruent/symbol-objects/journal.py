"""Export the existing allocator's ordered writes. Reconfirm effects using regular product functions."""
from pathlib import Path
import sys
src,out=map(Path,sys.argv[1:])
body=src.read_text()
move=body[body.index('private def moveTable ('):]
move=move[:move.index('fresh false >>= finish false')+len('fresh false >>= finish false')]
move=move.replace('private def moveTable (','private def moveWrites (').replace(': E ByteArray := do',': E Writes := do',1)
move=move.replace('return emit staged ws','return plan ++ ws')
edit=body[body.index('def realize ('):body.index('  let out := emit src (indices ++ atSource ++ placements)',body.index('def realize ('))]
edit=edit.replace('def realize (','private def replacementWrites (').replace('E { out // Realizes src out request ∧ PathEffect src out request keepPool }','E Writes').replace('  let wanted := old.map request\n','')
edit+='  return (indices ++ atSource ++ placements)\n'
tail="""
def subscriptionPlans (src : ByteArray) : E (Writes × Writes) := do
  let first ← moveWrites (← image src) src none id
  let mid := emit src first
  require (mid == (← moveTable (← image src) src none id)) "movement schedule differs"
  let req := replaceNeeded [("libold.so".toUTF8,"libanswer.so".toUTF8)]
  let second ← replacementWrites mid req
  require (emit mid second == (← edit mid req)) "replacement schedule differs"
  return (first,second)

end Editor.Dynamic
def main (args : List String) : IO Unit := do
  let [src,dir] := args | throw <| IO.userError "source and directory"
  let (first,second) ← IO.ofExcept (Editor.Dynamic.subscriptionPlans (← IO.FS.readBinFile src))
  let d : System.FilePath := dir
  for (label,ws) in [("move",first),("replace",second)] do
    let mut manifest := ""
    for ((pos,bs),i) in ws.zipIdx do
      manifest := manifest ++ s!"{pos} {i}\\n"
      IO.FS.writeBinFile (d / s!"{label}-{i}.bin") bs
    IO.FS.writeFile (d / label) manifest
"""
out.write_text(body+'\nnamespace Editor.Dynamic\nopen Acquisition Header\n'+move+'\n'+edit+tail)
