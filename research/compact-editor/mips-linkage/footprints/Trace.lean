import Editor.Dynamic

open Editor

def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    let ((_,ps),(_,ss)) ← IO.ofExcept (Header.readDirectory b)
    let root := ss.toList.find? (·.kind == 6)
    let areas := fun (a : List Header.Area) => a.map fun s => (s.pos,s.len)
    match Dynamic.memorySupport b ps ss root with
    | none => IO.println s!"{path} refused"
    | some m => IO.println s!"{path} {areas m.ranges} {areas m.destinations}"
