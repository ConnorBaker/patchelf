import Editor.Copy
import Editor.Section
open Editor Header

def directoryCopy (b : ByteArray) := (readDirectory b).map (fun _ => ())
def sectionCopy (b : ByteArray) := (table b b false).map (fun _ => ())
def sectionCountCopy (b : ByteArray) : Except String Unit := do
  unless (← tableSpec b false).count != 0 do
    throw "no section headers. The input file is probably a statically linked, self-decompressing binary"
def countedSections (b : ByteArray) : Except String Unit := do
  unless (← tableSpec b false).count != 0 do
    throw "no section headers. The input file is probably a statically linked, self-decompressing binary"
  discard (table b b false)
def namedCopy (b : ByteArray) : Except String Unit := do
  let (_,rows) ← Section.rows b false
  let pool := (← Section.stringTable b rows).file.bytes b
  for row in rows[1:] do discard (StringPool.lookup pool row.nameIndex)

theorem sectionCountCopy_fromSource (b : ByteArray) (s : TableSpec)
    (read : tableSpec b false = .ok s) (present : s.count ≠ 0) : sectionCountCopy b = .ok () := by
  simp [sectionCountCopy,read,present,bind,Except.bind,pure,Except.pure]

def main (files : List String) : IO Unit := do
  for f in files do
    let b ← IO.FS.readBinFile f
    for (name,read) in [("directory",directoryCopy),("sections",sectionCopy),("count",sectionCountCopy),
        ("countedSections",countedSections),("named",namedCopy),("admission",copyAdmission)] do
      match check b >>= fun _ => read b with
      | .error e => IO.println s!"{name}\t{f}\t{e}"
      | .ok () =>
        IO.FS.writeBinFile (f++"."++name) b
        IO.println s!"{name}\t{f}\tOK"
