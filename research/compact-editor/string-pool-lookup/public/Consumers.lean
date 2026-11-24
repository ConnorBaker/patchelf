import Agreement
import SourceFile
import Slot

open Editor Header Dynamic
open private selectedLookup from Agreement
open private Image image Image.pool Image.references Image.operands readings Operand Operand.index Reference Reference.mk from Editor.Dynamic

namespace PublicScan

private abbrev Reader := ByteArray → Nat → Except String ByteArray

theorem sameReader : StringPool.lookup = selectedLookup :=
  funext fun pool => funext fun offset => StringPool.native_lookup_eq_selected pool offset

private def references (read : Reader) (v : Image) (src : ByteArray) : Except String (List Reference) := do
  (← Image.operands v src).mapM fun op => return Reference.mk op (← read (Image.pool v) (Operand.index op))

theorem originalReferences (v : Image) (src : ByteArray) :
    Image.references v src = references selectedLookup v src := by
  change references StringPool.lookup v src = _
  rw [sameReader]

private def observed (read : Reader) (src : ByteArray) : Except String Observations := do
  return readings (← references read (← image src) src)

theorem originalObservation (src : ByteArray) :
    observe src = observed selectedLookup src := by
  change observed StringPool.lookup src = _
  rw [sameReader]

private def predicted (read : Reader) (src : ByteArray) (req : Request) : Except String Writes := do
  let v ← image src
  return (← references read v src).foldl (Resident.writes (format src) req (Resident.winner (Image.pool v) req)) []

theorem originalPrediction (src : ByteArray) (req : Request) :
    Resident.prediction src req = predicted selectedLookup src req := by
  change predicted StringPool.lookup src req = _
  rw [sameReader]

theorem admitted (src : ByteArray) (old new : String) {ws}
    (yes : (Resident.certifiedWrites src old new).map Subtype.val = some ws) :
    predicted selectedLookup src (replaceNeeded [(old.toUTF8,new.toUTF8)]) = .ok ws := by
  cases h : Resident.certifiedWrites src old new with
  | none => simp [h] at yes
  | some w =>
    have found : w.val = ws := by simpa [h] using yes
    rw [← originalPrediction,← found]
    exact w.property.1

end PublicScan
#print axioms PublicScan.originalObservation
#print axioms PublicScan.admitted
