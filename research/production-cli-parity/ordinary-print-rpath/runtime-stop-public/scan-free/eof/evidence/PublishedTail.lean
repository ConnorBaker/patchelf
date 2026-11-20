import StopTailMain
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
private def checkFile (file output : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let dst ← IO.FS.readBinFile output
  let x ← IO.ofExcept (StopTailMain.witness src)
  let part := FileTrailer.split src x.pe.elf
  let tail := src.extract part.body.size src.size
  let editedBody := StoredNeeded.emit x.body (x.bodyRead.words x.body)
  let actual ← IO.ofExcept (RuntimePathStop.read dst)
  unless dst == editedBody ++ tail do throw (IO.userError "full file differs from source-directed prefix plus original suffix")
  unless dst == StoredNeeded.emit src (x.fullRead.words src) do throw (IO.userError "full file differs from full-source word assignment")
  unless dst.extract x.body.size dst.size == tail do throw (IO.userError "final suffix differs")
  unless x.fullRead.rows.filter DynamicRows.retained == actual.rows &&
    x.fullRead.linkedRefs == actual.linkedRefs && x.fullRead.runtimeRefs == actual.runtimeRefs do
    throw (IO.userError "reopened rows or string roles differ")
  unless (← IO.ofExcept (osPathPayloads src)) == (← IO.ofExcept (osPathPayloads dst)) do
    throw (IO.userError "ordered OS payloads differ")
  let holes := StopTrailer.active src part
  for hole in holes do
    unless src.extract hole.start hole.stop == dst.extract hole.start hole.stop do
      throw (IO.userError "source data in a hole changed")
  IO.println s!"{file}\t{output}\t{part.body.size}\t{tail.size}\t{holes.size}\t{x.fullRead.rows.length}\t{actual.rows.length}"
def publishedFiles : IO Unit := do
  let some roster ← IO.getEnv "STOP_PUBLISHED_PAIRS" | throw (IO.userError "missing STOP_PUBLISHED_PAIRS")
  for row in (← IO.FS.readFile roster).splitOn "\n" do
    if row.isEmpty then continue
    let [src,dst] := row.splitOn "\t" | throw (IO.userError "expected two paths")
    checkFile src dst
#eval publishedFiles
