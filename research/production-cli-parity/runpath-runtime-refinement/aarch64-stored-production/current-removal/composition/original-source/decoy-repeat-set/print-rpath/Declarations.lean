import Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView

def ordered (rs : Array (Nat × Nat)) (p : ByteArray) : Except String (Array (Nat × List UInt8)) := do
  (rs.filter (fun z => z.1 == 15 || z.1 == 29)).mapM (fun row => do
    let (tag,s) ← readRef p row
    return (tag,s.data.toList))

def sectionPaths (src : ByteArray) (v : View) (byName : Bool) := do
  let dyn ← v.section src ".dynamic"
  if dyn.kind == 8 then throw "SHT_NOBITS"
  let strings ← if byName then v.section src ".dynstr" else
    v.sections[dyn.link]?.elim (.error "missing numeric linked pool") Except.ok
  ordered (← v.format.rows src dyn.file) (strings.file.bytes src)

def mappedPaths (src : ByteArray) (v : View) := do
  let r ← v.directStringRole src "runtime origin" "runtime coordinate" "missing tag"
  ordered r.rows (r.pool.bytes src)

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let v ← IO.ofExcept (view src)
    let name := (System.FilePath.mk file).fileName.getD ""
    IO.println <| String.intercalate "\t" [name, (repr (sectionPaths src v true)).pretty 10000,
      (repr (sectionPaths src v false)).pretty 10000,(repr (mappedPaths src v)).pretty 10000]
