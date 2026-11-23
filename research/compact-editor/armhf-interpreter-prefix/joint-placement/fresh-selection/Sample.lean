import Exact
open Editor
def main (args : List String) : IO Unit := do
  let [src,text,expect,out] := args | throw (IO.userError "source text expected dest")
  let b ← IO.FS.readBinFile src
  let path := text.toUTF8
  match WindowFile.source b path (some 4096) with
  | .error e =>
    if expect != "reject" then throw (IO.userError e)
    let .ok ordinary := Interpreter.set b path (some 4096) | throw (IO.userError "ordinary identity refused")
    unless ordinary == b do throw (IO.userError "expected full byte identity")
    IO.println s!"source resources declined: {e}; ordinary identity verified"
  | .ok g =>
    if expect == "reject" then throw (IO.userError "unexpected admission")
    let .ok issued := Interpreter.set b path (some 4096) | throw (IO.userError "ordinary SET refused")
    let proposal := Header.emit b (g.ws++g.after)
    let forced := WindowFile.noEarlier b path g.s g.ps g.r
    unless expect == (if forced then "exact" else "any") do throw (IO.userError s!"different earlier geometry: {forced}")
    if forced && proposal != issued then throw (IO.userError "not chosen")
    IO.println s!"geometrically forced={forced}, original={b.size}, candidate={proposal.size}, same public winner={decide (proposal = issued)}, stages={g.ws.length}+{g.after.length}"
    IO.FS.writeBinFile out issued
