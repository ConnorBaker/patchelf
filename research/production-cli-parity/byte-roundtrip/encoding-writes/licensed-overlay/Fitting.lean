import Patchelf.Elf.Splice
import Patchelf.Elf.StoredNeeded
open Patchelf.Elf ClassView StoredNeeded

theorem oneFitting (src b : ByteArray) (pos : Nat) (fit : pos + b.size ≤ src.size) :
    oneCopy src pos b = Encoder.splice src pos b := by
  simp [oneCopy, Encoder.splice, fit, Nat.min_eq_left (show b.size ≤ src.size-pos by omega)]

/-- The reversed assignment order is necessary, even when all assignments fit. -/
theorem fittingWrites (src : ByteArray) (ws : Words)
    (fits : ∀ w ∈ ws, w.1.pos + w.2.size ≤ src.size) :
    emit src ws = ws.reverse.foldl (fun acc w => Encoder.splice acc w.1.pos w.2) src := by
  rw [List.foldl_reverse]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have fit := fits w (by simp)
    have tail := ih (fun v hv => fits v (by simp [hv]))
    change oneCopy (emit src ws) w.1.pos w.2 = Encoder.splice _ w.1.pos w.2
    rw [oneFitting _ _ _ (by simpa using fit), tail]

theorem licensedWrites (h : Licensed src ws reads) :
    emit src ws = ws.reverse.foldl (fun acc w => Encoder.splice acc w.1.pos w.2) src := by
  apply fittingWrites
  intro w mem
  obtain ⟨fit, length, _⟩ := h.1 w mem
  simpa only [← length] using fit

private def buf : ByteArray := ⟨#[10,20,30]⟩
private def w (pos len : Nat) (b : Array UInt8) : Span × ByteArray := (⟨pos,len⟩,⟨b⟩)
private def fwd (ws : Words) := ws.foldl (fun a w => Encoder.splice a w.1.pos w.2) buf
def main : IO Unit := do
  for (label,words,stored,encoded,licensed) in [
      ("partial", [w 2 2 #[90,91]], #[10,20,90], #[10,20,30], false),
      ("different", [w 1 1 #[40],w 1 1 #[50]], #[10,40,30], #[10,50,30], false),
      ("equal", [w 1 1 #[40],w 1 1 #[40]], #[10,40,30], #[10,40,30], true),
      ("declared empty", [w 1 0 #[90]], #[10,90,30], #[10,90,30], false),
      ("outside", [w 8 1 #[90]], #[10,20,30], #[10,20,30], false)] do
    unless (emit buf words).data == stored && (fwd words).data == encoded &&
        decide (Licensed buf words []) == licensed do throw (IO.userError label)
    IO.println s!"{label} {repr stored} {repr encoded} {licensed}"
  let paired := [w 1 1 #[40], w 1 1 #[40]]
  unless !(decide (Licensed buf paired [⟨1,1⟩])) do throw (IO.userError "live differing reader")
  unless decide (Licensed buf paired [⟨2,1⟩]) do throw (IO.userError "live adjacent reader")
  IO.println "two agreeing assignments, retained byte 1 refuses and retained byte 2 accepts"
#print axioms fittingWrites
#print axioms licensedWrites
