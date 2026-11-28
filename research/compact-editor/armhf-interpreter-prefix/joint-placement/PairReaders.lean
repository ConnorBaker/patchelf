import PairPlacement
import ElfTheory.Interpreter
import Editor.Interpreter

open ElfTheory Editor
set_option autoImplicit false

def allReaders (src file : ByteArray) (originalVA : Nat) (width : Nat) (renamed := false) (lostOriginal := false) (originalPaths := false) : Bool := Id.run do
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let some o := Removal.original? src true | return false
  let some f := Removal.original? file true | return false
  let some ip := if originalPaths then (Editor.Interpreter.named src).toOption else some "/lib/ld-linux-aarch64.so.1".toUTF8
    | return false
  let paths := if originalPaths then Removal.roleNames 29 o.tables o.rows else some [[path],[path],[path]]
  let dependencies := if renamed then o.lines.map (·.map fun n => if n == "libc.so.6".toUTF8 then "libc.so.7".toUTF8 else n) else o.lines
  unless (Removal.roleNames 29 f.tables f.rows) == paths &&
    f.lines == dependencies && (Interpreter.readFile file.data.toVector) == some ip.data.toList do return false
  unless [Editor.Interpreter.named file, Editor.Interpreter.printName file, Editor.Interpreter.runtime file,
    Editor.Interpreter.mappedName file].all (fun r => r.toOption == some ip) do return false
  return o.root.pages.all fun q => Id.run do
    let some a := Header.filePage? o.root.programs q originalVA (originalVA+width) | return false
    let some b := Header.filePage? f.root.programs q originalVA (originalVA+width) | return false
    let old := src.extract a.2 (a.2+width)
    let after := file.extract b.2 (b.2+width)
    if lostOriginal then
      return a.1 == b.1 && old[0]? == some 13 && after == ByteArray.mk (Array.replicate width 0)
    return a.1 == b.1 && old == after

def main (args : List String) : IO Unit := do
  let [file, dest, mode, offset, width] := args | throw (IO.userError "source destination constructor subscriber-offset width")
  let src ← IO.FS.readBinFile file
  let n := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let i := "/lib/ld-linux-aarch64.so.1".toUTF8
  let address := 0x400000 + offset.toNat!
  if mode == "existing" || mode.startsWith "renamed" || mode.startsWith "baseline" then
    unless allReaders src (← IO.FS.readBinFile dest) address width.toNat! (mode != "existing") (mode.endsWith "lost") (mode.startsWith "baseline") do
      throw (IO.userError "different final readings")
    return
  let choose : Nat → Nat → Nat := if mode == "low" then PairPlacement.extendsLowByte else fun needed _ => needed
  let some o := PairPlacement.packet src n i [] choose | throw (IO.userError "no jointly permitted offer")
  let out := Header.emit src o.writes
  unless allReaders src out address width.toNat! do throw (IO.userError "different final readings")
  IO.FS.writeBinFile dest out
  IO.println s!"{out.size} bytes, {o.held.length} originally enrolled areas"
