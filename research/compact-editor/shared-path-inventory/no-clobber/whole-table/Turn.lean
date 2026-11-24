import Reback
import Order

open Editor Header Dynamic

/-- Supplied construction for the two GNU package fixtures; its required index
    spells the requested name in the unchanged original pool. -/
def supplied (src : ByteArray) (tag index : Nat) (name : ByteArray) : Except String ByteArray := do
  let old ← prefixWords src
  let before := old.dropLast
  let some term := old.getLast? | throw "missing terminator"
  unless term.1 == 0 && (tag == 1 || (tag == 14 && !before.any (·.1 == 14))) do
    throw "unsupported request"
  if before.any (fun r => [0x6ffffdfd,0x7ffffffd,0x7fffffff].contains r.1) then
    throw "positional flags and filter dependencies require a separate interpretation"
  let (oldFile,shadow) ← Reback.copyLoad src
  let (site,_) ← prefixSite shadow
  let rows := if tag == 1 then OrderedNeeded.insert index before else before ++ [(tag,index)]
  let words := rows ++ [term]
  let raw := prefixBytes (Header.format shadow) words .empty
  unless raw.size ≤ site.entry.file.len do throw "no spare cell"
  let out := emit shadow [(site.entry.file.pos,raw)]
  let original ← read src
  let fresh ← read out
  let needed := fun (ns : Names) => ns.filterMap fun (t,n) => if t == 1 then some n else none
  unless (← prefixWords out) == words && oldFile.bytes out == oldFile.bytes src do throw "failed table read"
  unless (tag != 14 || (← soname out) == some name) &&
    needed fresh == (if tag == 1 then name :: needed original else needed original) do throw "failed name read"
  return out

def main (args : List String) : IO Unit := do
  let [src,dst,tag,index,name,mode] := args | throw (IO.userError "src dst tag index name mode")
  let bytes ← IO.FS.readBinFile src
  let tag := tag.toNat!
  let name := name.toUTF8
  let construct := if mode == "head" then do
    let (fixed, shadow) ← Reback.copyLoad bytes
    let out ← Dynamic.prependNames shadow tag [name]
    unless fixed.bytes bytes == fixed.bytes out do throw "changed original table"
    return out
  else supplied bytes tag index.toNat! name
  IO.FS.writeBinFile dst (← IO.ofExcept construct)
