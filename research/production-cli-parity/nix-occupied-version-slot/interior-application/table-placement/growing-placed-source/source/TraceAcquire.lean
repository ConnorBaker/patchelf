import TraceCapture
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.SymbolTrace
structure Acquisition (b : ByteArray) where
  value : PathNameSource
  seen : pathNameSource b = .ok (some value)
  obs : Observation b value

attribute [local irreducible] pathNameSource core trace
set_option maxHeartbeats 800000
def acquireReads (b : ByteArray)
    (v : View) (f : Format) (sz : Nat) (rd : Reads)
    (eq : pathNameSource b = core v f b.size (actual v f b))
    (size : b.size = sz) (transport : rd.Supports (actual v f b)) : E (Acquisition b) := do
  let ⟨opt,run⟩ ← StoredNeeded.marked (trace v f sz rd)
  let some data := opt | throw "no planned path/name roles"
  have reached := SymbolTrace.projected v f sz rd (some data) run
  have actualRead := core_refines _ _ _ transport _ reached
  have seen : pathNameSource b = .ok (some (data.value v)) := eq.trans (size ▸ actualRead)
  return ⟨data.value v,seen,⟨f,v,rd,data,rfl,transport.counts⟩⟩

def acquireOriginal (b : ByteArray) : E (Acquisition b) := do
  let ⟨f,fmt⟩ ← StoredNeeded.marked (identify (b.extract 0 16))
  let ⟨gate⟩ ← guard (eligible f b = false) "unsupported original"
  let ⟨v,vh⟩ ← StoredNeeded.marked (view b)
  let ids : (actual v f b).Supports (actual v f b) :=
    ⟨fun _ _ => id,fun _ _ => id,fun _ => id,fun _ _ _ => id,fun _ _ => id,
     fun _ _ _ => id,fun _ _ _ => id,fun _ _ _ _ => id⟩
  acquireReads b v f b.size (actual v f b) (actual_core fmt gate vh) rfl ids

def acquirePlanned (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval)
    (ord : r.start ≤ r.stop) (old : r.stop ≤ src.size) (cl : Clear t r) : E (Acquisition (filled src t r)) := do
  let ⟨facts⟩ ← imageFacts m src r ord old cl
  let cs ← captureRuntime m
  let w := worldReads m src r ord old cl facts cs
  let rd : PlannedReads m.v m.v.format (filled src t r) := {
    slice := fun s => do
      let ⟨d,h⟩ ← slice m src r ord old cl s
      return ⟨d,congrArg Except.ok h⟩
    rows := linkedRows m src r ord old cl
    worlds := w.worlds, dynamic := w.dynamic, extent := w.extent, pool := w.pool
    counts := fun ls rows => certifiedCounts m src r ord old cl ls rows facts.active.machine facts.size
    bytes := symbolBytes m src r ord old cl }
  acquireReads _ _ _ (encodedFileSize t) rd.toReads
    (actual_core facts.active.format facts.active.supported facts.viewOk) facts.size rd.supports
def acquireEncoded (m : PlannedView t) : E (Acquisition (encodeBody t)) := by
  let z : FileTrailer.Interval := ⟨0,0⟩
  simpa only [z,zeroFilled] using acquirePlanned m ByteArray.empty z (Nat.le_refl _) (Nat.zero_le _) (zeroClear t)

end FixedOrigin.GrowingNames.SymbolTrace
#print axioms FixedOrigin.GrowingNames.SymbolTrace.acquirePlanned
