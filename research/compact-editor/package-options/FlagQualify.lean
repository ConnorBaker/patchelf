import Editor.Dynamic
open Editor Header Dynamic
/-- Source-only fixture qualification; the driver compares the actual command separately. -/
private def qualify (b : ByteArray) : Except String (Writes × List WordRow × String) := do
  Header.check b
  let (s,t) ← prefixSite b
  let f := format b
  let a := s.entry.file
  let table := a.bytes b
  let old ← wordsIn f table
  let some i := old.findIdx? (fun r => r.1 == flags1) | throw "absent"
  let xs := old.dropLast
  let (terminalTag,terminal) := old.getLast!
  let v := xs[i]!.2 ||| nodeflib
  let stride := 2*f.width
  let j := i*stride
  let (head,post) := (b.extract 0 a.pos,b.extract a.stop b.size)
  let left := table.extract 0 j
  let tag := table.extract j (j+f.width)
  let was := table.extract (j+f.width) (j+stride)
  let tail := table.extract (j+stride) table.size
  unless i<xs.length && b==head++(left++tag++was++tail)++post && left.size==j && tag.size==f.width &&
      was.size==f.width && table.size==(table.size/stride)*stride && xs.length<table.size/stride &&
      a.pos==head.size && a.len==table.size && (s.names.stop≤head.size || head.size+table.size≤s.names.pos) &&
      directoryFree b a.pos a.len && xs.all (·.1 != 0) && terminalTag==0 &&
      old==xs++[(0,terminal)] do throw "original geometry"
  for k in [:xs.length] do
    unless (← cellAt f table k) == xs[k]! do throw "original cell"
  unless (← cellAt f table xs.length) == (0,terminal) do throw "original stop"
  unless ((flagWords old).findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0) do throw "effective"
  unless v != xs[i]!.2 do throw "already enabled"
  flagPermission b t.2 s.table.2 s.entry old i v
  unless (← cellAt f (tag++f.encode v f.width) 0) == (xs[i]!.1,v) do throw "wire"
  return ([flagWrite f s.entry i v], flagWords old,
    s!"{f.width*8}bit big={f.big} i={i} {xs[i]!.2}→{v} at {a.pos+j+f.width}")

private def test (b : ByteArray) : Except String String := do
  let (writes,expected,label) ← qualify b
  let out ← noDefaultLib b
  unless out == emit b writes && out != b && (← prefixWords out) == expected do throw "conclusion"
  return label

def main (args : List String) : IO Unit := do
  for p in args do
    IO.println s!"{p}: {repr (test (← IO.FS.readBinFile p))}"
