import Payload

namespace Editor.I386Placement
open Header Dynamic
deriving instance DecidableEq for Format
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry

/-- A certificate on source resources for the 27-byte grouped allocation. -/
def fromOriginal (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (spans : List Area) (alignment : Nat) (pageSize : Option Nat) :
    Except String (PLift (freshPlace src payload ps ss metadata support spans alignment pageSize =
      .ok (plan src payload) ∧ (Area.mk 8480 payload.size).bytes (emit src (plan src payload).2.2) = payload)) := do
  let ⟨typ, readType⟩ ← MonadAttach.attach (m := ExceptT String Id) (fmt.read src 16 2)
  let ⟨bits, readBits⟩ ← MonadAttach.attach (m := ExceptT String Id) (offsetBits fmt (fmt.encode 52 4) 28 spans)
  if h : format src = fmt ∧ src.size = 7328 ∧ typ = 2 ∧ payload.size = 27 ∧ ps = programs ∧
      alignment = 1 ∧ pageSize = some 4096 ∧ bits = 0 ∧
      (allocationOccupancy ps ss support 4096 true).all (fun a => !a.overlaps ⟨134520832,315⟩) ∧
      support.destinations.all (fun d => !d.overlaps ⟨134512692,256⟩ && !d.overlaps ⟨134520832,288⟩) then
    return ⟨by
      obtain ⟨hf,hs,rfl,hlen,rfl,rfl,rfl,rfl,clear,dests⟩ := h
      exact ⟨actual src payload ss metadata support spans hf hs readType hlen readBits
        (fun r hr => by simpa using (List.all_eq_true.mp clear r hr)) dests,afterGroup src payload hs⟩⟩
  throw "source geometry does not reserve this grouped i386 placement"
end Editor.I386Placement
