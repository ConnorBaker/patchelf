import Editor.Dynamic
open Editor Header Dynamic
def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args.head!
  let (s,t) ← IO.ofExcept (prefixSite b)
  let f := format b
  let body := s.entry.file
  let old ← IO.ofExcept (wordsIn f (body.bytes b))
  for cut in [0,old.length-2,old.length-1] do
    let xs := old.take cut
    let declared := xs ++ [(0,133)]
    let add := [(29,17)]
    let raw := prefixPayload b s.entry declared add cut
    let permission := prefixPermission b t.2 s.table.2 s.entry declared add raw none cut
    let candidate := insertPrefix b t.2 s.table.2 s.entry declared add none cut
    let pos := body.pos+cut*(2*f.width)
    let bytes := prefixBytes f add (b.extract pos (pos+2*f.width))
    let target := bytes.copySlice 0 b pos bytes.size
    let showResult := match candidate with
      | .error e => e
      | .ok dst => s!"same as promised file={dst == target}"
    IO.println s!"real stop {old.length-1}, supplied {cut}, permission {repr permission}, {showResult}"
