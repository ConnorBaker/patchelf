import OwnedInterpreter
import ElfTheory.FirstPathO32

open Editor Editor.Header ElfTheory

def main (args : List String) : IO Unit := do
  let name :: files := args | throw (IO.userError "expected desired name and files")
  for file in files do
    let src ← IO.FS.readBinFile file
    let some o := Removal.original? src true | throw (IO.userError "missing dynamic roots")
    let s ← IO.ofExcept (Editor.Interpreter.site src)
    let p ← IO.ofExcept (Editor.Interpreter.firstInterp (← IO.ofExcept (Section.rows src true)))
    let f := Header.format src
    let raw := name.toUTF8.push 0
    let size := f.putWord s.entry.base (f.rowSize false) raw.size
    let targets := [Area.mk s.entry.file.pos raw.size, Area.mk size.1 size.2.size]
    let regions (xs : List Area) := (xs.filter fun x => targets.any x.overlaps).map fun x => (x.pos,x.len)
    let b := (Dynamic.memorySupport src o.root.programs o.root.sections).map (fun m => fileReaders o.root.programs m.ranges)
    let small := if o.root.machine == 8 then FirstPathO32.protect? src o.root o.rows o.root.programs targets
      else Removal.subscribers? src o.root o.rows targets
    IO.println s!"{file} source-segment {(p.file.pos,p.file.len)} target={(targets.map fun a => (a.pos,a.len))} broad={b.map regions} small={small.map regions}"
