import RelocationTransport
import GrowingCaller
open Patchelf.Elf Encoder ClassView
namespace FixedOrigin.Normal

def Core.relocations (p : Core src text) : Except String (PLift
    (retainRuntimeRelocations src p.raw = .ok () ∧ retainRuntimeRelocations src p.out = .ok ())) := do
  let ⟨v,original⟩ ← StoredNeeded.marked (ClassView.view src)
  let ⟨raw⟩ ← Relocations.certify src (Version.encoded p.a.table.placed) v p.view.v original p.view.seen
  have stop := Nat.add_sub_of_le p.a.q.ordered
  have fit : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ src.size := by rw [stop]; exact p.a.q.oldFit
  have room : p.a.r.start+(p.a.r.stop-p.a.r.start) ≤ encodedFileSize p.a.table.placed := by rw [stop]; exact p.a.q.clear.1
  have filled := p.view.filled src fit room (by
    unfold ViewClear Separate
    have q := p.a.q.clear
    have ordered := p.a.q.ordered
    unfold Clear IntervalDisjoint at q
    simp only [Layout.ehdrSize] at q
    exact ⟨by omega,by omega,by omega⟩)
  let ⟨last⟩ ← Relocations.certify src
    (Version.filled src p.a.table.placed p.a.r.start (p.a.r.stop-p.a.r.start) fit room)
    v p.view.v original filled.1
  return ⟨raw,last⟩
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.Core.relocations
