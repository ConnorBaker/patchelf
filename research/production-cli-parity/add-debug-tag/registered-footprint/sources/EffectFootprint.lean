import PublicObjects
import RuntimeInitial
namespace Patchelf.Elf.ClassView.DebugTag
open StoredNeeded

/-- Reads of original file offsets, reads of loaded addresses, and writes
    performed by the original loader before the registered observation. -/
structure Footprint where
  file : List Span
  memory : List Span
  stores : List Span

def Head.newActive (h : Head) (n : Nat) : Span :=
  ⟨h.address+n*h.format.dynamic.size,h.format.dynamic.size+h.format.word⟩

def Footprint.permits (u : Footprint) (src : ByteArray) (h : Head) (n : Nat)
    (world : List LoadPages) : Bool :=
  decide (Licensed src (h.words n) u.file) &&
  u.file.all (fun s => !s.overlaps (h.format.dynamic.locate .value (h.table.pos+n*h.format.dynamic.size))) &&
  u.memory.all (fun m => h.liveClear n m && objectProtected src (h.words n) world m) &&
  u.stores.all (fun m => !m.overlaps (h.newActive n))

/-- No restriction on equal original file bytes. Loaded reads have a later
    phase at which the generic debug pointer is unknown. Original stores
    must leave the new active record and following terminating tag intact. -/
theorem Footprint.reads (u : Footprint)
    (permits : u.permits src h n world = true) :
    (∀ s ∈ u.file, s.bytes (emit src (h.words n)) = s.bytes src) ∧
    (∀ s ∈ u.memory, h.liveClear n s = true ∧ ∃ value,
      objectPayload h.view src world s = .ok value ∧
      objectPayload h.view (emit src (h.words n)) world s = .ok value) ∧
    ∀ s ∈ u.stores, s.overlaps (h.newActive n) = false := by
  obtain ⟨⟨⟨lic,_⟩,live⟩,stores⟩ := (show
    ((decide (Licensed src (h.words n) u.file) = true ∧ _) ∧ _) ∧ _ from by
      simpa only [Footprint.permits,Bool.and_eq_true] using permits)
  refine ⟨fun s member => emit_read (of_decide_eq_true lic) member,?_,?_⟩
  · intro s member
    obtain ⟨future,safe⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp live s member)
    have support := NeededReplacement.objectProtected_sound safe
    obtain ⟨v,old⟩ := DebugObjects.payload_ok h.view support
    exact ⟨future,v,old,(support.payload _ _).trans old⟩
  · intro s member
    simpa using List.all_eq_true.mp stores s member
end Patchelf.Elf.ClassView.DebugTag
