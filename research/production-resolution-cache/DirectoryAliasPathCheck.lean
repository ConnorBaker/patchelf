import IndependentPath
import IntervalAssignments

open Editor Editor.Header ElfTheory IndependentFile

private def remaining {x a b : Prop} [Decidable b] (_ : x = (a ∧ b)) := decide b

private def reread (o : Removal.Original src) (mid : ByteArray) :
    Option (PLift (PathTransport.OriginalReads o mid)) := do
  let f ← Removal.original? mid
  letI : Decidable (PathTransport.fields f.root = PathTransport.fields o.root) := by
    unfold PathTransport.fields; simp only [Prod.mk.injEq]; infer_instance
  if h : PathTransport.fields f.root = PathTransport.fields o.root ∧ f.rows = o.rows ∧
      f.tables = o.tables ∧ f.lines = o.lines then return ⟨f,h⟩ else none

def main (args : List String) : IO Unit := do
  let [input,output,kind] := args | throw (IO.userError "expected input output apart|overlap")
  let src ← IO.FS.readBinFile input
  let some g := roots? src | throw (IO.userError "original")
  let some o := bind? g (g.p.file.pos,g.p.va+104) | throw (IO.userError "note origins")
  let some external := o.storage? .named | throw (IO.userError "retained resources")
  let p := o.plan [] .named external
  let mid := emit src p.writes
  unless decide (p.room src) == (kind == "apart") && IntervalAssignments.feasible src p.writes p.held &&
      remaining (show available o [] .named external = (_ ∧ _) from rfl) do
    throw (IO.userError "unexpected source resource")
  let some placement := PathTransport.placement? o.old mid "$ORIGIN/z".toUTF8 false false (reread o.old mid)
      (fun b n f => OriginalFitting.sourceWith? b n f false) (frame o)
    | throw (IO.userError "path roots, placement or retention")
  let final := emit mid placement.slot.writes
  let some got := IndependentNote.observe final | throw (IO.userError "published note")
  let want := target g.b
  unless got.named == want.named && got.loaderByPage == want.loaderByPage && got.carriers == want.carriers do
    throw (IO.userError "original note target")
  IO.FS.writeBinFile output final
