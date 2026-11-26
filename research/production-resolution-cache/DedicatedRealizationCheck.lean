import DedicatedRealization
import ResidualFile

open Editor Editor.Header Editor.ResolutionNote DedicatedRealization

def main (args : List String) : IO Unit := do
  let [input,output,mode] := args | throw (IO.userError "expected source, output and expected result")
  let src ← IO.FS.readBinFile input
  if mode == "subscriber" then
    unless (derive? src).isNone && (derive? src [] .elected).isNone && (ResidualFile.erase? src).isNone do
      throw (IO.userError "expected enrolled object to prevent both edits")
    return
  let some d := derive? src | do
    unless mode == "shared" && (ResidualFile.erase? src).isSome do throw (IO.userError "unexpected refusal")
    return
  unless mode == "dedicated" do throw (IO.userError "unexpected realization")
  let some old := ResidualFile.bind? src d.meaning | throw (IO.userError "legacy binding")
  unless old.writes == d.plan.writes && old.held.all (d.plan.held.contains ·) &&
      d.plan.held.all (old.held.contains ·) && ResidualFile.erase? src == some d.out &&
      OccurrenceErase.remaining src == some (state d.out) do throw (IO.userError "different file or held areas")
  let some ((_,ps),_) := (readDirectory src).toOption | throw (IO.userError "program directory")
  let some r := ps.find? (fun e => e.kind == 4 && e.va == d.sectionRow.va) |
    throw (IO.userError "active record")
  let pos := r.base + (format src).lowByte 4
  let changed : Area := ⟨pos,1⟩
  let adjacent : Area := ⟨pos+1,1⟩
  unless changed.bytes src != changed.bytes d.out && adjacent.bytes src == adjacent.bytes d.out &&
      (derive? src [changed]).isNone && (ResidualFile.erase? src [changed]).isNone &&
      (derive? src [d.sectionRow.file]).isNone do throw (IO.userError "enrolled changing bytes")
  let some permitted := derive? src [adjacent] | throw (IO.userError "unchanged neighbor refused")
  unless permitted.out == d.out && ResidualFile.erase? src [adjacent] == some permitted.out do
    throw (IO.userError "unchanged neighbor changed the file")
  let some all := derive? src [] .elected | throw (IO.userError "elected retirement refused")
  let copies := backings .elected src all.sectionRow all.program
  unless state all.out == state d.out && copies.all (fun a =>
      a.bytes all.out == DedicatedDirectory.blankBytes a.len) do throw (IO.userError "elected copy survives")
  if let some separate := copies.find? (fun a => !a.overlaps d.sectionRow.file) then
    let observer : Area := ⟨separate.pos,1⟩
    unless (derive? src [observer]).isSome && (derive? src [observer] .elected).isNone do
      throw (IO.userError "detached subscriber did not distinguish physical retirements")
  else
    unless all.out == d.out do throw (IO.userError "same bindings changed the file")
  IO.FS.writeBinFile output d.out
