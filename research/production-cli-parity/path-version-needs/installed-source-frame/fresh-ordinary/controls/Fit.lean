import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
open MappedPathSet
private def status : Except String α → String
  | .ok _ => "ok"
  | .error e => "error " ++ e
def main (args : List String) : IO Unit := do
  let [srcFile,req,dst] := args | throw (IO.userError "source request output-prefix")
  let src ← IO.FS.readBinFile srcFile
  let text ← IO.FS.readBinFile req
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no elected source")
  IO.println s!"supported={supported s true} bounded={bounded s} pools={s.linked.map (·.pool.size)} worlds={s.worlds.map Prod.fst} multiple={CLI.PathOccurrences.multiple s}"
  for (r,area) in ← IO.ofExcept (pools src s) do
    IO.println s!"role pool {area.pos}+{area.len} names={(roleNames s r true).length} pathRows={r.rows.filter (fun x => pathTag x.1)}"
  match spellingPlan src s text false with
  | .error e => IO.println s!"source spellingPlan error {e}"
  | .ok (ws,rs) => IO.println s!"source spellingPlan words={ws.length} reads={rs.length} licensed={decide (StoredNeeded.Licensed src ws rs)}"
  IO.println s!"shortened={status (shortened src s text false)}"
  let opts : CLI.FlagArgs := { values := [("--set-rpath",.inr text)] }
  try
    let cheap ← CLI.ordinaryPathOutput opts {} src true
    IO.FS.writeBinFile (dst++".cheap") cheap
    IO.println s!"ordinaryPathOutput=ok cheapCheck={status (CLI.PathOccurrences.check src s text false cheap)}"
    match CLI.PathOccurrences.checkOrRepair src s text false cheap with
    | .ok out => IO.FS.writeBinFile (dst++".preferred") out; IO.println s!"preferred=ok identicalCheap={out == cheap}"
    | .error e => IO.println s!"preferred=error {e}"
  catch e => IO.println s!"ordinaryPathOutput=error {e}"
  let published ← IO.FS.readBinFile dst
  let some after ← IO.ofExcept (pathNameSource published) | throw (IO.userError "no emitted roles")
  IO.println s!"published allRoles={normalize after.meaning == setMeaning s.meaning text false} policies={policies after == policies s} reloc={status (retainRuntimeRelocations src published)} objects={(← IO.ofExcept (initialObjectsAt src s)) == (← IO.ofExcept (initialObjectsAt published after))} versions={status (PathVersionNeeds.check src s published after)}"
