import GeometrySource
import QueryTrace
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion Fields.Columns
namespace I386Image.Model

def oldWindow (p : Model) (s : Span) : Span := ⟨oldAt p.cut p.advance s.pos,s.len⟩
def Aperture (p : Model) (s : Span) : Prop :=
  physical p.cut p.advance (p.oldWindow s).pos=s.pos ∧
  (p.oldWindow s).pos+s.len≤p.src.size ∧ Window p.cut p.advance p.move (p.oldWindow s)
instance : Decidable (Aperture p s) := by unfold Aperture; infer_instance

def window (p : Model) (s : Span) := sparse p.src p.ws (p.oldWindow s)

variable {p : Model} {s : Span}
theorem window_eq (g : p.Frame) (a : p.Aperture s) :
    s.bytes p.out = p.window s := by
  obtain ⟨pos,fit,clear⟩ := a
  have h := projected p.src p.ws g.install (p.oldWindow s) fit clear
  rw [pos] at h
  unfold window sparse
  rw [dif_pos (show (p.oldWindow s).pos+(p.oldWindow s).len≤p.src.size from fit)]
  exact h

theorem abi (g : p.Frame) : p.out[7]?=(p.datum 8)[7]? := by
  rw [← p.identBytes g]; exact (original_prefix_byte (by decide)).symm

/-- Run a traced observer only on its supplied source windows. The frame proves
    that every span it elects has the same bytes in the actual placement. -/
private def traceAt (p : Model) (g : p.Frame) (q : Q α) (spans : List Span)
    (bytes : Span → ByteArray) : Except String {r // q.run p.out=.ok r} := do
  let image := emit (ByteArray.mk (Array.replicate p.size 0)) (spans.map fun s => (s,bytes s))
  let ⟨(a,reads),seen⟩ ← getRead (q.run image)
  let ⟨granted⟩ ← demand (∀ s ∈ reads, p.Aperture s ∧ p.window s=s.bytes image)
    "cache window differs from the source projection"
  return ⟨(a,reads),q.replay seen (fun s hs => (window_eq g (granted s hs).1).trans (granted s hs).2)⟩

private def cacheBind (input : ByteArray) (p : Model) (g : p.Frame)
    (k : (View × (Nat → Slot → Nat) × (Nat → Slot → Nat)) → Q Unit) :
    Except String (PLift (∃ reads, (tables p.size >>= k).run p.out=.ok ((),reads))) := do
  let ⟨(a,hs),tablesOk⟩ ← traceAt p g (tables p.size) [p.v.ehdr,p.v.pht,p.v.sht] p.window
  let some names := a.1.sections[a.1.names]? | throw "missing section names"
  let notes ← runtimeNoteAreas a.1 p.size a.2.1
  let ⟨((),rs),namesOk⟩ ← traceAt p g (k a) (names.file :: notes.map (·.area))
    (fun s => (p.oldWindow s).bytes input)
  return ⟨hs++rs,bind_read.mpr ⟨a,hs,rs,tablesOk,namesOk,rfl⟩⟩

/-- Inspect proposed directory fields, then apply the actual cache-name and NOTE
    interpreter to original payload bytes at its elected physical origins. -/
def cacheReads (input : ByteArray) (p : Model) (g : p.Frame) :
    Except String (PLift (∃ reads, (noRuntimeCache p.out.size).run p.out=.ok ((),reads))) := do
  let ⟨ready⟩ ← (by
    unfold noRuntimeCache
    apply cacheBind input p g :
    Except String (PLift (∃ rs, (noRuntimeCache p.size).run p.out=.ok ((),rs))))
  return ⟨by simpa only [placed_size _ _ g.install] using ready⟩
end I386Image.Model
#print axioms I386Image.Model.cacheReads
