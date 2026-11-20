import TraceProjection
import GrowingPathSource
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.SymbolTrace
structure Observation (b : ByteArray) (s : PathNameSource) where
  f : Format
  v : View
  rd : Reads
  data : Source f rd
  projected : data.value v = s
  countOK : ∀ ls rows c, rd.counts ls rows = .ok c → v.runtimeNameCounts64 b ls rows = .ok c

attribute [local irreducible] pathNameSource core trace
set_option maxHeartbeats 800000
private def fromReads (b : ByteArray) (s : PathNameSource) (seen : pathNameSource b = .ok (some s))
    (v : View) (f : Format) (sz : Nat) (rd : Reads)
    (eq : pathNameSource b = core v f b.size (actual v f b))
    (size : b.size = sz) (transport : rd.Supports (actual v f b)) : E (Observation b s) := do
  let ⟨opt,run⟩ ← StoredNeeded.marked (trace v f sz rd)
  let some data := opt | throw "no symbol provenance"
  have reached := SymbolTrace.projected v f sz rd (some data) run
  have actualRead := core_refines _ _ _ transport _ reached
  have coreOld : core v f sz (actual v f b) = .ok (some s) := size ▸ eq.symm.trans seen
  have val : data.value v = s := Option.some.inj (Except.ok.inj (actualRead.symm.trans coreOld))
  return ⟨f,v,rd,data,val,transport.counts⟩

def original (b : ByteArray) (s : PathNameSource) (seen : pathNameSource b = .ok (some s)) :
    E (Observation b s) := do
  let ⟨f,fmt⟩ ← StoredNeeded.marked (identify (b.extract 0 16))
  let ⟨gate⟩ ← guard (eligible f b = false) "unsupported original"
  let ⟨v,vh⟩ ← StoredNeeded.marked (view b)
  let ids : (actual v f b).Supports (actual v f b) :=
    ⟨fun _ _ => id,fun _ _ => id,fun _ => id,fun _ _ _ => id,fun _ _ => id,
     fun _ _ _ => id,fun _ _ _ => id,fun _ _ _ _ => id⟩
  fromReads b s seen v f b.size (actual v f b) (actual_core fmt gate vh) rfl ids

def planned (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval)
    (ord : r.start ≤ r.stop) (old : r.stop ≤ src.size) (cl : Clear t r) (s : PathNameSource)
    (seen : pathNameSource (filled src t r) = .ok (some s)) : E (Observation (filled src t r) s) := do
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
  fromReads _ s seen _ _ (encodedFileSize t) rd.toReads
    (actual_core facts.active.format facts.active.supported facts.viewOk) facts.size rd.supports
end FixedOrigin.GrowingNames.SymbolTrace
