import SlotReference
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace NixReference

/-- Either the planned spelling or one original licensed occurrence provides
intentional reference membership. Equal-valued overlaps are admitted. -/
def Live (src : ByteArray) (slot : MappedPathSet.VersionSlot src) (key : ByteArray) : Prop :=
  query slot.bytes key = true ∨ ∃ p ∈ starts src key,
    Licensed src [(slot.span,slot.bytes)] [⟨p,32⟩]

theorem Live.emitted (width : key.size = 32) (h : Live src slot key) :
    query (emit src [(slot.span,slot.bytes)]) key = true := by
  rcases h with planned | ⟨p,hit,licensed⟩
  · exact planned_query (area := slot.span) (bytes := slot.bytes) width slot.licensed (by simp) planned
  · exact retained licensed hit

def liveResource (src : ByteArray) (slot : MappedPathSet.VersionSlot src) (key : ByteArray) :
    Except String (PLift (Live src slot key)) := do
  if planned : query slot.bytes key = true then return ⟨Or.inl planned⟩
  else if original : ∃ p ∈ starts src key, Licensed src [(slot.span,slot.bytes)] [⟨p,32⟩] then
    return ⟨Or.inr original⟩
  else throw "intentional reference is neither planned nor source-protected"

def slotResourceWide (src : ByteArray) (slot : MappedPathSet.VersionSlot src)
    (obsolete live : ByteArray) : Except String (PLift (
      let out := emit src [(slot.span,slot.bytes)]
      query out obsolete = false ∧ query out live = true ∧
        ∀ r ∈ slot.reads, r.bytes out = r.bytes src)) := do
  let covered ← qualify src [(slot.span,slot.bytes)] obsolete []
  if width : live.size = 32 then
    let live ← liveResource src slot live
    return ⟨absent ⟨slot.licensed.1,by simp⟩ covered.down,
      live.down.emitted width,fun _ member => emit_read slot.licensed member⟩
  else throw "live reference must contain32bytes"

set_option linter.unusedSimpArgs false in
theorem prior_admitted (old : slotResource src slot obsolete live = .ok yes) :
    slotResourceWide src slot obsolete live = .ok yes := by
  cases hc : qualify src [(slot.span,slot.bytes)] obsolete [] with
  | error message => simp [slotResource,bind,pure,Except.bind,Except.pure,Functor.map,hc] at old
  | ok certificate =>
    by_cases width : live.size = 32
    · by_cases planned : query slot.bytes live = true
      · simp [slotResourceWide,bind,pure,Except.bind,Except.pure,Functor.map,hc,width,liveResource,planned]
      · simp [slotResource,bind,pure,Except.bind,Except.pure,Functor.map,hc,width,planned] at old
    · simp [slotResource,bind,pure,Except.bind,Except.pure,Functor.map,hc,width] at old

end NixReference
#print axioms NixReference.Live.emitted
#print axioms NixReference.prior_admitted
