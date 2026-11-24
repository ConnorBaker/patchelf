import Editor.Dynamic
open Editor

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let ((_,ps),(_,ss)) ← IO.ofExcept (Header.readDirectory src)
    let p ← IO.ofExcept (Section.namedEntry src ".plt".toUTF8)
    let some m := Dynamic.memorySupport src ps ss | throw (IO.userError "unknown linkage footprint")
    let a := Header.Area.mk p.va p.file.len
    unless m.destinations.contains a && m.ranges.any (·.covers a) do
      throw (IO.userError "missing complete procedure linkage table")
    IO.println s!"{path}: {a.pos} + {a.len}"
