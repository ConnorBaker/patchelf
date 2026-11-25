import Editor.FirstRunpath

open Editor Header Dynamic

private def read (src : ByteArray) (va off : Nat) : Except String Bool := do
  let (_, ps) ← Section.rows src true
  let (_, ss) ← Section.rows src false
  let d ← (← Section.inSections src ss).lookup ".dynamic".toUTF8
  let worlds := pageSizes.filter (compatible ps)
  let some support := memorySupport src ps ss (some d) none (some worlds) | throw "unresolved support"
  return worlds == pageSizes && support.ranges.any (·.covers ⟨va,1⟩) &&
    worlds.all (fun q => filePagesWith ps q (fun flags => flags &&& 4 != 0) off va 1)

def main (args : List String) : IO Unit := do
  let [srcFile, outFile, address, oldOff, newOff] := args | throw <| IO.userError "invalid arguments"
  let src ← IO.FS.readBinFile srcFile
  let out ← IO.FS.readBinFile outFile
  let [va,o,n] := [address,oldOff,newOff].filterMap String.toNat? | throw <| IO.userError "invalid coordinates"
  let path := ("/lib/" ++ String.ofList (List.replicate 200 'r')).toUTF8
  let built ← IO.ofExcept (FirstRunpath.realize src path)
  unless built == out && (← IO.ofExcept (read src va o)) && (← IO.ofExcept (read out va n)) do
    throw <| IO.userError "constructor, enrolled object or virtual origin disagrees"
