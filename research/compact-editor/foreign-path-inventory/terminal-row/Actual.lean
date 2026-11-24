import Terminal
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic TerminalRow
open private image sourcePages Image.ps Image.load Image.strtab from Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [original,input,i,expected] := args | throw <| IO.userError "source index numeric-output"
  let src ← IO.FS.readBinFile input
  let some index := i.toNat? | throw <| IO.userError "bad index"
  let v ← IO.ofExcept (image (← IO.FS.readBinFile original))
  let worlds := some (sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info)))
  let (s,t) ← IO.ofExcept (prefixSite src worlds)
  let old ← IO.ofExcept (wordsIn (format src) (s.entry.file.bytes src))
  let out ← IO.ofExcept (insertPrefix src t.2 s.table.2 s.entry old [(29,index)] worlds (old.length-1))
  unless out == (← IO.FS.readBinFile expected) do throw <| IO.userError "registered writer differs"
  IO.println "actual insertPrefix accepted the exact numeric output"
