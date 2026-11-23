import CheckedGroup
import Editor.Interpreter
open Editor Header
def exercise (s path : String) (src raw : ByteArray) (page : Option Nat) : IO Unit := do
  let (site,ps,metadata,support,spans) ← IO.ofExcept (Interpreter.placementArguments src)
  let selected := I386Placement.fromOriginal src raw ps.2 site.table.2 metadata support spans site.entry.alignment page
  let (i,va,ws) ← IO.ofExcept (Dynamic.freshPlace src raw ps.2 site.table.2 metadata support spans site.entry.alignment page)
  let out := emit src ws
  let (pht,programs) ← IO.ofExcept (Section.rows out true)
  let worlds := pageSizes.filter (Header.compatible programs)
  let sec := site.entry
  let good := (Area.mk i raw.size).bytes out == raw && worlds.contains 4096 && worlds.all (fun q =>
    Header.filePagesWith programs q (fun flags => flags &&& 4 != 0) i va raw.size)
  unless good do throw (IO.userError "allocated/loaded payload disagrees with actual fresh PHT")
  let normal := Interpreter.set src (raw.extract 0 (raw.size-1)) page
  let result := match normal with | .ok _ => "ok" | .error _ => "refused"
  IO.println s!"{s} {path} {page} certified={selected.isOk} pos={i} va={va} actualPHT={pht.pos} observedWorlds={worlds} public={result} oldField={sec.file.pos}"
def main (args : List String) : IO Unit := do
  for a in args do
    let src ← IO.FS.readBinFile a
    let name := (System.FilePath.mk a).fileName.getD "input"
    let path := "/lib/ld-linux-aarch64.so.1"
    exercise name path src (path.toUTF8.push 0) (some 4096)
    if name == "original" then
      exercise name path src (path.toUTF8.push 0) (some 8192)
      let alternate := "/lib/ld-linux-barch64.so.1"
      exercise name alternate src (alternate.toUTF8.push 0) (some 4096)
