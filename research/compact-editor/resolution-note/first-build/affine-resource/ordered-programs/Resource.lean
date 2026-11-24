import Admission
import Rows
open Editor Header Dynamic
namespace Affine
structure Choice (src : ByteArray) (n : Nat) (ps ss : Array Entry) (md : List Area) (s : MemorySupport)
    (spans : List Area) (alignment : Nat) (page extra : Option Nat) where
  layout : Layout
  writes : ∀ payload : ByteArray, payload.size = n →
    freshPlace src payload ps ss md s spans alignment page extra = .ok (layout.realize src payload ps.size extra)
  appends : page = none → layout.cut = none

/-- Original header/LOAD readings, elected permissions, request options and payload length are enough.
    The actual byte string and the emitted ELF are not inputs to this construction. -/
def fromOriginal (src : ByteArray) (n : Nat) (ps ss : Array Entry) (md : List Area) (s : MemorySupport)
    (spans : List Area) (alignment : Nat) (page extra : Option Nat) : E (Choice src n ps ss md s spans alignment page extra) := do
  let ⟨l,ok⟩ ← witness (gather src n ps ss md s spans alignment page extra)
  return ⟨l,fun body size => by rw [←agrees,placed,size,ok]; rfl,fun hp => by
    subst page
    have h := defaultAppends src n ps ss md s spans alignment extra
    simpa only [ok,Except.map,Except.ok.injEq] using h⟩

/-- An earlier sufficient source theorem for the shipping chooser retains its exact result. -/
theorem carries {src payload ps ss md s spans alignment page extra output}
    (old : freshPlace src payload ps ss md s spans alignment page extra = .ok output) :
    ∃ c, fromOriginal src payload.size ps ss md s spans alignment page extra = .ok c ∧
      c.layout.realize src payload ps.size extra = output := by
  rw [←agrees,placed] at old
  cases h : gather src payload.size ps ss md s spans alignment page extra with
  | error e => simp [h,Except.map] at old
  | ok l =>
    simp [h,Except.map] at old
    simp [fromOriginal,witness_ok h,bind,Except.bind,pure,Except.pure,old]
end Affine
#print axioms Affine.fromOriginal
#print axioms Affine.carries
