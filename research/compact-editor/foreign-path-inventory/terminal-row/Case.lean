import Terminal
open Editor Header Dynamic TerminalRow

/-- Check source resources before producing any bytes. The source may already carry the
    layout's new pool and its updated STRTAB/STRSZ words. -/
def candidate (src : ByteArray) (idx : Nat) : Except String (ByteArray × List WordRow) := do
  let (s,_) ← prefixSite src
  let _ ← Section.site src ".dynamic".toUTF8
  let f := format src
  let body := s.entry.file.bytes src
  let words ← wordsIn f body
  let xs := words.dropLast
  let some (0,term) := words.getLast? | throw "source lacks stop"
  if xs.any (fun r => r.1 == 15 || r.1 == 29) then throw "path already present"
  let stride := 2*f.width
  let a := s.entry.file.pos
  let b := a+xs.length*stride
  let c := b+stride
  let e := s.entry.file.stop
  let pre := src.extract 0 a
  let left := src.extract a b
  let slot := src.extract b c
  let spare := src.extract c (c+stride)
  let tail := src.extract (c+stride) e
  let post := src.extract e src.size
  unless (pre++left)++(slot++spare)++(tail++post) == src && a == pre.size && body == left++slot++spare++tail &&
      s.entry.file.len == body.size && left.size == xs.length*stride && slot.size == stride && spare.size == stride &&
      body.size%stride == 0 && xs.length+1 < body.size/stride && idx < 256^f.width do throw "table capacity"
  unless directoryFree src b (slot++spare).size && (s.names.stop ≤ b || c+stride ≤ s.names.pos) do throw "directory overlap"
  for j in [:xs.length] do
    let got ← cellAt f left j
    unless got == xs[j]! && got.1 != 0 do throw "original row"
  let old ← cellAt f slot 0
  unless old == (0,term) do throw "original stop"
  return (TerminalRow.write src b idx, xs++[(29,idx),(0,term)])

def main : List String → IO Unit
  | [input, ix, dest] => do
    let src ← IO.FS.readBinFile input
    let (out,want) ← IO.ofExcept (candidate src (← IO.ofExcept (Option.elim ix.toNat? (.error "bad index") Except.ok)))
    unless (← IO.ofExcept (prefixWords out)) == want do throw <| IO.userError "fresh DYNAMIC mismatch"
    let spelling := match namedNames? out with
      | .ok (some ns) => reprStr (ns.filterMap fun (tag,b) => if tag == 29 then String.fromUTF8? b else none)
      | .ok none => "no names"
      | .error e => s!"name error {e}"
    IO.FS.writeBinFile dest out
    IO.println s!"{want.length-2} retained ordinals, RUNPATH {ix}, NULL {want.getLast!}, names {spelling}"
  | _ => throw <| IO.userError "expected source index destination"
