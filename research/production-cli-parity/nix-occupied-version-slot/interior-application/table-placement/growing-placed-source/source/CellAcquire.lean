import CellOrigins
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.SymbolTrace
def Origins (o : Observation b s) := (∀ c ∈ o.data.symbols, CellOrigins.Linked o.v (actual o.v o.f b) c) ∧
  (∀ r ∈ o.data.linked, CellOrigins.sharing r) ∧ ∀ w ∈ o.data.worlds, ∀ r ∈ w.2, CellOrigins.sharing r

structure Registered (b : ByteArray) where
  acquired : Acquisition b
  origins : Origins acquired.obs
attribute [local irreducible] pathNameSource core trace
set_option maxHeartbeats 800000
def originReads (b : ByteArray)
    (v : View) (f : Format) (sz : Nat) (rd : Reads)
    (eq : pathNameSource b = core v f b.size (actual v f b))
    (size : b.size = sz) (transport : rd.Supports (actual v f b)) : E (Registered b) := do
  let ⟨opt,run⟩ ← StoredNeeded.marked (trace v f sz rd)
  let some data := opt | throw "no planned path/name roles"
  have reached := SymbolTrace.projected v f sz rd (some data) run
  have actualRead := core_refines _ _ _ transport _ reached
  have seen : pathNameSource b = .ok (some (data.value v)) := eq.trans (size ▸ actualRead)
  have all := CellOrigins.evidence v f sz rd _ run _ rfl
  let a : Acquisition b := ⟨data.value v,seen,⟨f,v,rd,data,rfl,transport.counts⟩⟩
  return ⟨a,by
    refine ⟨?_,all.2⟩
    intro c member
    obtain ⟨sec,mem,kind,pool,ix,got⟩ := all.1 c member
    exact ⟨sec,mem,kind,pool,ix,transport.slice _ _ got⟩⟩

def originPlanned (m : PlannedView t) (src : ByteArray) (r : FileTrailer.Interval)
    (ord : r.start ≤ r.stop) (old : r.stop ≤ src.size) (cl : Clear t r) : E (Registered (filled src t r)) := do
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
  originReads _ _ _ (encodedFileSize t) rd.toReads
    (actual_core facts.active.format facts.active.supported facts.viewOk) facts.size rd.supports
def originEncoded (m : PlannedView t) : E (Registered (encodeBody t)) := by
  let z : FileTrailer.Interval := ⟨0,0⟩
  simpa only [z,zeroFilled] using originPlanned m ByteArray.empty z (Nat.le_refl _) (Nat.zero_le _) (zeroClear t)

end FixedOrigin.GrowingNames.SymbolTrace
