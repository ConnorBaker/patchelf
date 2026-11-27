import IntervalAssignments
import IndependentFile

open Editor Editor.Header Editor.ResolutionNote IndependentNote IndependentFile ResidualFile

private def binaryWords (n : Nat) : List ByteArray :=
  (List.range (2^n)).map fun value => ⟨Array.ofFn (n := n) fun i => ((value >>> i.val) % 2).toUInt8⟩

private def exhaustive : IO Unit := do
  let words := binaryWords 3
  let areas := (List.range 4).flatMap fun p => (List.range (4-p)).map (Area.mk p)
  let writes := areas.flatMap fun a => (binaryWords a.len).map (a.pos,·)
  let mut count := 0
  for src in words do
    for x in writes do for y in writes do
      for held in [] :: areas.map ([·]) do
        let ws := [x,y]
        let reads (out : ByteArray) :=
          ws.all (fun w => (IntervalAssignments.site w).bytes out == w.2) &&
          held.all (fun a => a.bytes out == a.bytes src)
        let fits := IntervalAssignments.feasible src ws held
        unless fits == words.any reads && (!fits || reads (emit src ws)) do
          throw <| IO.userError "interval inverse disagrees with enumeration of all byte files"
        count := count+1
  IO.println s!"{count} in-bounds binary-file comparisons"

-- The two original directory assignments, the original retirement, and the
-- other original conditions are elected by the same binder as the ordinary eraser.
def main (args : List String) : IO Unit := do
  exhaustive
  let [dir] := args | throw <| IO.userError "directory containing the three package pairs"
  for (name,disjoint,ok) in [("apart",true,true),("agrees",false,true),("conflict",false,false)] do
    let src ← IO.FS.readBinFile (dir++"/"++name++".so")
    let expected ← IO.FS.readBinFile (dir++"/"++name++"-out.so")
    let some g := roots? src | throw <| IO.userError ("roots "++name)
    let some o := bind? g (g.p.file.pos,g.p.va+104) | throw <| IO.userError "source binding"
    let some external := o.storage? .named | throw <| IO.userError "subscribers"
    let p := o.plan [] .named external
    let ps := DedicatedDirectory.replacedRows o.t.base o.projected o.t.rows
    let other := (check (src.extract 0 64)).isOk && o.labels.base != o.s.base &&
      DedicatedLabels.unmatched o.s.rows o.s.base (o.labels.file.bytes src) sectionName &&
      contiguous src.size ps && quiet src.size (format src) ps o.needs.cells &&
      pageSizes.all fun q => Editor.Header.compatible ps q == Editor.Header.compatible o.original.programTable.2 q
    let want := target g.b
    let some got := observe expected | throw <| IO.userError "expected file unreadable"
    unless other && preserves src p.held p.writes && (derive? src).isSome == disjoint &&
        IntervalAssignments.feasible src p.writes p.held == ok &&
        emit src p.writes == expected && got.named == want.named &&
        got.loaderByPage == want.loaderByPage && got.carriers == want.carriers do
      throw <| IO.userError ("unexpected assignments, bytes or readings: "++name)
    IO.println s!"{name}: ordinary {disjoint}, compatible {ok}, expected complete file and readings"

#print axioms IntervalAssignments.feasible_iff
