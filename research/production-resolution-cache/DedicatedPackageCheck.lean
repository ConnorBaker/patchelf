import DedicatedPath

open Editor.ResolutionNote

def main (args : List String) : IO Unit := do
  let [source,erased,mode] := args.take 3 | throw (IO.userError "expected input, output and certificate expectation")
  let src ← IO.FS.readBinFile source
  if mode == "refused" then
    unless (DedicatedSource.certify? src).isNone && (ResidualFile.erase? src).isNone do
      throw (IO.userError "source or edit unexpectedly admitted")
    let some roles := OccurrenceErase.interpret src | throw (IO.userError "missing original occurrence")
    let some p := ResidualFile.bind? src roles | throw (IO.userError "missing original bindings")
    let candidate := Editor.Header.emit src p.writes
    let read ← IO.ofExcept (inspect candidate)
    unless p.room src && read.named == some none && read.runtime.isEmpty do
      throw (IO.userError "the retired row should still select a named payload at index zero")
    IO.println "original byte permissions hold; retired row selects an empty named payload; no mapped cache"
    return
  let out ← match DedicatedSource.certify? src, mode with
    | some c, "certified" =>
      have _ : ResidualFile.erase? src = some c.out := c.selected
      have _ : OccurrenceErase.remaining src = some (state c.out) := c.notes
      pure c.out
    | none, "shared" =>
      let some answer := ResidualFile.erase? src | throw (IO.userError "shared carrier edit also refused")
      pure answer
    | _, _ => throw (IO.userError s!"unexpected source qualification for {source}")
  unless ResidualFile.erase? src == some out && OccurrenceErase.remaining src == some (state out) do
    throw (IO.userError "original residual differs from the materialized file")
  IO.FS.writeBinFile erased out
  if let some path := (args[3]? : Option String) then
    let name := "$ORIGIN/z".toUTF8
    let some ticket := DedicatedPath.set? src name | throw (IO.userError "path certificate refused")
    unless ResidualPath.set? src name == some ticket.val do
      throw (IO.userError "path certificate and ordinary composition disagree")
    IO.FS.writeBinFile path ticket.val
