import Editor.Dynamic
open Editor Header Dynamic

/-- Inspect the callback's actual file origin through a fresh page election. -/
def cells (src : ByteArray) : Except String (Entry × Entry × Array Entry × Nat) := do
  let (_,ps) ← Section.rows src true
  let (_,ss) ← Section.rows src false
  let arr ← (← Section.inSections src ss).lookup ".fini_array".toUTF8
  let [relro] := ps.toList.filter (·.kind == 0x6474e552) | throw "expected one RELRO"
  let target ← (format src).read src arr.file.pos 8
  return (arr,relro,ps,target)

def main (args : List String) : IO Unit := do
  let [src,out] := args | throw (IO.userError "expected original, output")
  let a ← IO.FS.readBinFile src
  let b ← IO.FS.readBinFile out
  let (old,ro,ps,_) ← IO.ofExcept (cells a)
  let (arr,fresh,qs,target) ← IO.ofExcept (cells b)
  let rows ← IO.ofExcept (prefixWords a)
  let aligned := if old.alignment == 0 then 0 else old.alignment.gcd arr.va
  unless arr.alignment == aligned && arr.va % (max 1 aligned) == 0 && arr.va % 8 == 0 do
    throw (IO.userError "section alignment differs from the anchored array placement")
  unless rows.filter (·.1 == 13) == [(13,target)] && arr.va+8 == old.va &&
    arr.file.len == old.file.len+8 && b.extract (arr.file.pos+8) arr.file.stop == old.file.bytes a do
    throw (IO.userError "prepended function or retained cells differ")
  let worlds := pageSizes.filter (compatible ps)
  unless worlds == pageSizes.filter (compatible qs) do throw (IO.userError "supported pages differ")
  let protectedAt := fun (r : Entry) (q addr : Nat) => r.va/q*q ≤ addr && addr+8 ≤ (r.va+r.extent)/q*q
  for q in worlds do
    unless filePagesWith qs q (· == 6) arr.file.pos arr.va arr.file.len &&
      filePagesWith ps q (· == 6) old.file.pos old.va old.file.len &&
      protectedAt fresh q arr.va == protectedAt ro q old.va do throw (IO.userError "page reading differs")
    IO.println s!"{q} {arr.file.pos} {arr.va} {target} {protectedAt fresh q arr.va}"
