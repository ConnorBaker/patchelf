import Commute
open Patchelf Elf ClassView CLI
namespace TypedPlaced
/-- The original supplies an entire family of layouts. After acquisition the only
    request premise is a failed string lookup on the original table. -/
def Family.uniform? (f : Family e v) : Option (PLift (∀ (o : Options) (s : PathNameSource) (raw : ByteArray),
    v.dynstr.findOffsetOf raw=none → (layout o e s v raw).IsValid)) :=
  if box : f.i<e.sections.size ∧ e.dynstrIdx=some f.i ∧ f.i≠e.header.shstrndx.toNat then
    some ⟨fun o s raw missing => from_anchor o e s v raw f.one f.zero missing f.ref f.room f.i f.hi f.pick
      f.separate f.old (congrArg (Array.map rowRead)
        (adapter_pool v e raw box.1 box.2.1 box.2.2 ⟨f.hi,_,f.old⟩))⟩
  else none
end TypedPlaced
#print axioms TypedPlaced.Family.uniform?
