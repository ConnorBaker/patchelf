import Forced
import PivotFile
open Editor Header Dynamic ForcedPath
open private Image Image.versionFrameQuery Image.versionExtents image versionBytes from Editor.Dynamic
open private dsoVersion from Pivot

private def compareFile (add : Bool) (name text expected : String) (fetches : Nat) : IO Unit := do
  let src ← IO.FS.readBinFile name
  let some grant := fromOriginal? add src text | throw (IO.userError "source qualification declined")
  let out := emit src grant.writes
  unless out == (← IO.FS.readBinFile expected) do throw (IO.userError "source assignment differs")
  if let some tool ← IO.getEnv "VERSION_PIVOT_EDITOR" then
    let dest := name ++ ".inplace"
    IO.FS.writeBinFile dest src
    let run ← IO.Process.output {cmd := tool, args := (argv add dest text).toArray}
    unless run.exitCode == 0 && (← IO.FS.readBinFile dest) == out do throw (IO.userError "ordinary argv differs")
  let g ← IO.ofExcept (image out)
  let layout ← IO.ofExcept (Image.versionExtents g src [4096])
  let some x := (layout.map (versionBytes src)).lookup dsoVersion | throw (IO.userError "missing original modeled version")
  let query := (Image.versionFrameQuery g src.size x).run
  unless (query.spans src).length == fetches && Fit.Local.permits query src grant.writes do
    throw (IO.userError "different source trace")
  IO.println s!"{name}: {grant.writes.length} writes preserve {fetches} original reads"

#eval show IO Unit from do
  compareFile true "pair/before" "/tmp/elf-format-suite.CSK8BBKA/up/tests/scratch/add-rpath/libsB" "pair/after" 144
  compareFile false "pair/condaanswer" "$ORIGIN/../lib" "pair/conda-final" 195


/-- Two bare commands move an active spelling into previously zero bytes after cache removal. -/
private def movedPool (dir : System.FilePath) (add : Bool) (before drop after request : String) : IO Unit := do
  let src ← IO.FS.readBinFile (dir/before); let inner ← IO.FS.readBinFile (dir/drop); let out ← IO.FS.readBinFile (dir/after)
  let text := (← IO.FS.readFile (dir/request)).trimAsciiEnd.toString
  let old ← IO.ofExcept (printPath? src)
  let wanted := if add then SearchPath.append (old.getD .empty) text.toUTF8 else text.toUTF8
  let actual ← IO.ofExcept (ResolutionCache.edit src (fun _ => .ok true) (edit · (setSearchPath false wanted)))
  let erased ← IO.ofExcept (ResolutionNote.drop src)
  unless cacheMarker src && !cacheMarker inner && erased == inner && actual == out &&
    (fromOriginal? add src text).isNone && (fromOriginal? add inner text).isNone do throw (IO.userError "unexpected source coverage")
  let g ← IO.ofExcept (image out)
  let rs ← IO.ofExcept (Image.versionExtents g inner [4096])
  let some x := (rs.map (versionBytes inner)).lookup dsoVersion | throw (IO.userError "missing initial version")
  let q := (Image.versionFrameQuery g inner.size x).run
  let some last := (q.spans inner).getLast? | throw (IO.userError "missing original access")
  unless (q.run inner).toOption.isNone && (q.run out).isOk && last.pos == 3490 && last.len == 11 &&
    (last.bytes inner).data.all (· == 0) && last.bytes out == "GLIBC_2.34".toUTF8.push 0 do throw (IO.userError "different moved spelling")

#eval show IO Unit from do
  if let some dir ← IO.getEnv "VERSION_MOVED_POOL_CASES" then
    movedPool dir true "cached-before-add" "dropped-add" "cached-after-add" "cache-request"
    movedPool dir false "sym-before" "dropped-sym" "sym-after" "sym-request"
