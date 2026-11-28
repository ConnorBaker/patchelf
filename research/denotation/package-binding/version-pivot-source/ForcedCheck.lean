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
