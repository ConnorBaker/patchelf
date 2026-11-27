import IndependentPathSuccess
import PathPredictionCheck

namespace IndependentPathPrediction
open Editor Editor.Header ElfTheory IndependentFile IndependentPath

/-- Compute the branch output from source witnesses, independently of either
    the full candidate or public selection; the theorem predicts both. -/
def prediction (src name : ByteArray) (force : Bool) (policy : Retirement) (extra : List Area) : Option ByteArray := do
  let ⟨g,roots⟩ ← (roots? src).attach
  choose? g extra fun v => do
    if inside : Offered g extra v then
      let ⟨o,source⟩ ← (bind? g v).attach
      let ⟨ex,storage⟩ ← (o.storage? policy).attach
      if h : available o extra policy ex then
        let r : Result src extra policy := ⟨o,ex,h⟩
        let w ← PathPredictionCheck.witness? o.old o.s o.t o.labels (o.writes policy) name force (r.frame ++ extra) false
        let bytes := emit r.out w.slot.writes
        have _ : (candidate? g name force policy extra v).map Subtype.val = some bytes ∧
            (set? src name force policy extra).isSome :=
          from_source roots inside source storage h w.found w.chosen w.facts w.bounds w.kept w.before
            w.change w.here w.other w.names w.orig w.chosenSlot w.enrolled w.geometry w.paid.2
        return bytes
      else none
    else none

end IndependentPathPrediction
