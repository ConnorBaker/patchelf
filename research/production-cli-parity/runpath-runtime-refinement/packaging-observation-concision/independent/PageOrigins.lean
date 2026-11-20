import ProjectedObservation
import DirectBoundary
open ElfDenotation Growth DirectBoundary ProjectedObservation

private def uneven (changed : Bool) : Buffer :=
  ⟨128,fun i => if changed && i.val == 119 then 1 else 0⟩

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "INPUT")
  let raw ← IO.FS.readBinFile file
  let src := Buffer.ofByteArray raw
  let doc ← IO.ofExcept (readBoundary src)
  let w : Window := ⟨4096,56,64⟩
  for b in [false,true] do
    let legacy := InsertionViews.coherent (uneven b) 0 4096 1 (materialize (uneven b) w)
    let recomputed := coherentAt (uneven b) 0 4096 1 w
    unless legacy == !b && recomputed == legacy do throw (IO.userError "PHT origins")
    IO.println s!"unequal origins 0 and 64, changed last consulted byte={b}, coherent={recomputed}"
  let extent := doc.image.header.phoff.val + 56 * doc.image.programs.length
  let truncated := Buffer.ofByteArray (raw.extract 0 extent)
  for page in [4096,16384,65536] do
    let old := (InsertionViews.pageView truncated doc.image page doc.image.programs.length).map (fun r => (r.1,r.2.2))
    let current := pageView truncated doc.image page doc.image.programs.length
    match old,current with
    | .error e,.error e' =>
      unless e == e' && e == "RX window not fully file-backed" do throw (IO.userError e)
      IO.println s!"PHT bytes fit in {extent}, rounded page {page} rejects: {e}"
    | _,_ => throw (IO.userError "expected rejection")
