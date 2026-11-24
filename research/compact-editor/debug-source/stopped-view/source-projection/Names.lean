import Insertion
open Editor Header Dynamic
def main (args : List String) : IO Unit := do
  let [input,output,pos] := args | throw (IO.userError "input output file-offset")
  let some where_ := pos.toNat? | throw (IO.userError "offset")
  let src ← IO.FS.readBinFile input
  let change : Writes := [(where_,"B".toUTF8)]
  let out := emit src change
  let (site,_) ← IO.ofExcept (prefixSite src)
  let original ← IO.ofExcept (prefixWords src)
  let fresh ← IO.ofExcept (prefixWords out)
  let predicted ← IO.ofExcept (wordsIn (format src) (Fit.projected src change site.entry.file))
  unless original == fresh && fresh == predicted do throw (IO.userError "numeric observations differ")
  for linked in [false,true] do
    let was ← IO.ofExcept (soname src linked)
    let now ← IO.ofExcept (soname out linked)
    unless was == some "AXX.so".toUTF8 && now == some "BXX.so".toUTF8 do throw (IO.userError "SONAME")
    IO.println s!"linked={linked} AXX.so→BXX.so; all {fresh.length} numeric rows agree"
  IO.FS.writeBinFile output out
