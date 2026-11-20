import TransferSource
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.UniformNotes
open FreshPath MappedWire
private local instance (a b c d : Nat) : Decidable (IntervalDisjoint a b c d) := by
  unfold IntervalDisjoint; infer_instance

private def oneSection (src : ByteArray) (t : ElfFile) (q : Span) : Except String ((i : Fin t.sections.size) × PLift (PayloadBacking src t q i)) := do
  let ⟨i,selected⟩ ← needSome (t.sections.findIdx? fun s => s.type != Layout.ShType.SHT_NULL &&
    s.type != Layout.ShType.SHT_NOBITS && s.offset.val == q.pos && s.encodedSize == q.len) "no matching NOTE section"
  let ⟨hi⟩ ← demand (i < t.sections.size) "section ordinal outside table"
  let ix : Fin t.sections.size := ⟨i,hi⟩
  let s := t.sections[ix]
  let ⟨active⟩ ← demand (s.type ≠ Layout.ShType.SHT_NOBITS ∧ s.type ≠ Layout.ShType.SHT_NULL) "section has no file payload"
  let ⟨sep⟩ ← demand (∀ j : Fin t.sections.size, i ≠ j.val → let other := t.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
    IntervalDisjoint other.offset.val (other.offset.val+other.encodedSize)
      s.offset.val (s.offset.val+s.encodedSize)) "another section writes the selected NOTE"
  let ⟨coord⟩ ← demand (q.pos = s.offset.val ∧ q.len = s.encodedSize) "section span differs"
  let ⟨bytes⟩ ← demand (s.writeContent = q.bytes src) "source NOTE bytes differ"
  return ⟨ix,⟨⟨selected,active,sep,coord,bytes⟩⟩⟩

private def cover (src : ByteArray) (t : ElfFile) (as : List RuntimeNoteArea) :
    Except String (PLift (∀ a ∈ as, ∃ i, PayloadBacking src t a.area i)) := do
  match as with
  | [] => return ⟨by simp⟩
  | a::as =>
    let ⟨ix,⟨one⟩⟩ ← oneSection src t a.area
    let ⟨rest⟩ ← cover src t as
    return ⟨by intro x hx; rcases List.mem_cons.mp hx with rfl|h; exact ⟨ix,one⟩; exact rest _ h⟩

def readSource (src : ByteArray) (t : ElfFile) (target : View) : Except String (Source src t target) := do
  let ⟨v,viewed⟩ ← marked (view src)
  let ⟨fmt⟩ ← demand (target.format = v.format) "format differs"
  let rawRows := raw v src v.pht.pos
  let ws ← phtWorlds v rawRows .both
  let some first := ws.head? | throw "no source worlds"
  let areas ← noteAreasIn v src.size rawRows [first.2.1]
  let before ← geometry v src.size rawRows areas
  let ⟨first,nonempty⟩ ← needSome before.worlds.head? "no elected source worlds"
  let after ← geometry target (encodedFileSize t) (ph target (phtWire t)) areas
  let ⟨layout⟩ ← demand (sig after.worlds = sig before.worlds) "elected loader shapes differ"
  let ⟨windows⟩ ← cover src t areas
  let ⟨rs,read⟩ ← marked (areas.mapM (·.meanings v.format src))
  return ⟨v,viewed,fmt,areas,before,first,nonempty,after,layout,windows,rs,read⟩
end Patchelf.Research.UniformNotes
