import WithRelocations
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd DirectRelocations
def main (args : List String) : IO Unit := do
  let [i,operand,res] := args | throw (IO.userError "source operand expected")
  let src ← IO.FS.readBinFile i
  let o ← IO.ofExcept (original src operand.toUTF8 "dst" i)
  let out := emit src o.q.ws
  let a := o.r.original
  let b := o.q.vf
  let se := a.dynamicExtents src a.pht.pos
  let te := b.dynamicExtents out b.pht.pos
  let #[old] := se | throw (IO.userError "old DYNAMIC")
  let ro ← IO.ofExcept (a.activeRuntimeRows src old.pos old.len none)
  let rr ← IO.ofExcept (runtimeRelocations src)
  let tr ← IO.ofExcept (runtimeRelocations out)
  let verdict := (retainedFile o).map (fun _ => ())
  let actual := retainRuntimeRelocations src out
  let good := res != "reject"
  unless verdict.isOk==good && actual.isOk==good do throw (IO.userError (reprStr (verdict,actual)))
  if good then
    unless out==(← IO.FS.readBinFile res) do throw (IO.userError "unexpected emitted file")
  else
    unless (match verdict,actual with | .error x,.error y => x=="changed original relocation record bytes" && y=="path edit changes runtime relocations" | _,_ => false) do throw (IO.userError "unexpected diagnostics")
  let diffs := (rr.2.zip tr.2).map fun (x,y) =>
    (x.role, (List.range x.records.size).filterMap fun i =>
      if x.records[i]?=y.records[i]? then none else some (i,x.records[i]!,y.records[i]!))
  IO.println (repr (se.map (fun x => (x.pos,x.len)),te.map (fun x => (x.pos,x.len)),Reloc.sites ro,
    rr.2.map (fun t => (t.role,t.records.size)),tr.2.map (fun t => (t.role,t.records.size)),diffs,verdict,actual))
