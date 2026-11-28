import ElfTheory.FirstPathPublication
import ElfTheory.Interpreter
import Editor.Interpreter

open ElfTheory Editor Editor.Header
open ElfTheory.FirstPath

def names (file : ByteArray) (name : ByteArray) := Id.run do
  return (Editor.Interpreter.named file).toOption == some name &&
    (ElfTheory.Interpreter.readFile file.data.toVector).map (fun b => ByteArray.mk b.toArray) == some name &&
    (Editor.Interpreter.mappedName file).toOption == some name

def trial (src path requested : ByteArray) (extra : List Area := []) : Option (ByteArray × Nat × Bool) := do
  let (o,pool) ← FirstPath.original? src path
  let run (v : Option Rebind) (i : Nat) := (List.range o.root.programs.size).findSome? fun idx => do
    let p ← candidate? o pool path extra idx v
    guard (names p.val.output requested)
    return (p.val.output,i,p.val.certificate?.isSome)
  (if names src requested then run none src.size else none) <|> (List.range 1).findSome? (fun i => do
    let v ← channel? o pool requested i
    run (some v) i)

def main (args : List String) : IO Unit := do
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let name := "/lib/ld-linux-aarch64.so.1".toUTF8
  for file in args do
    let src ← IO.FS.readBinFile file
    let single := FirstPath.set? src path
    let old ← IO.ofExcept (Editor.Interpreter.named src)
    let retained := trial src path old
    let changed := trial src path name
    IO.println s!"{file} selected {(single.map (·.size))} sameLengths {retained.map (·.1.size)} same {(retained.map Prod.fst) == single} changed {changed.map fun (b,i,cert) => (b.size,i,cert)}"
    if let some (b,_,_) := changed then
      IO.FS.writeBinFile ((file.splitOn "/").getLast! ++ ".shared") b
