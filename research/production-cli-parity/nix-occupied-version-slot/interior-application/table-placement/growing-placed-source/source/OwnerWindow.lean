import OriginalOwner
import RestoredRuntime
open Patchelf.Elf Encoder ClassView Patchelf.Research.TablePlacement Patchelf.Research.MappedWire
namespace FixedOrigin.Relocations.Independent
open Version

structure OriginalWindow (e t : ElfFile) (i : Nat) where
  bound : i < e.sections.size
  span : Span
  window : SectionWindow t span (e.sections[i]'bound).writeContent

def originalWindow (h : GrowRows.Source src e text)
    (r : TableResources page e (h.edited false)) (i : Nat) :
    Except String (OriginalWindow e r.placed i) := do
  let ⟨kept⟩ ← originalContent h r i
  let ⟨he⟩ ← ensure (i < e.sections.size) "original owner bound"
  let ⟨hp⟩ ← ensure (i < r.placed.sections.size) "placed owner bound"
  have same : (r.placed.sections[i]'hp).content = (e.sections[i]'he).content := by
    obtain ⟨_,_,same⟩ := kept
    exact same
  let ⟨file⟩ ← ensure ((e.sections[i]'he).type ≠ Layout.ShType.SHT_NOBITS ∧
    (e.sections[i]'he).type ≠ Layout.ShType.SHT_NULL) "unbacked original owner"
  have ty : (r.placed.sections[i]'hp).type = (e.sections[i]'he).type := by
    simp only [Section.type,same]
  return ⟨he,⟨(r.placed.sections[i]'hp).offset.val,(r.placed.sections[i]'hp).encodedSize⟩,
    ⟨⟨i,hp⟩,rfl,by
      change (e.sections[i]'he).writeContent = (r.placed.sections[i]'hp).writeContent
      unfold Section.writeContent
      rw [same],
      by
        change (r.placed.sections[i]'hp).type ≠ _
        rw [ty]; exact file.1,by
        change (r.placed.sections[i]'hp).type ≠ _
        rw [ty]; exact file.2⟩⟩

/-- No predicted byte comparison: source owner content reaches both real encoders. -/
theorem OriginalWindow.readings (w : OriginalWindow e t i) (m : PlannedView t)
    (src : ByteArray) (r : FileTrailer.Interval) (ordered : r.start ≤ r.stop)
    (oldFit : r.stop ≤ src.size) (clear : Clear t r) :
    w.span.bytes (encodeBody t) = (e.sections[i]'w.bound).writeContent ∧
    w.span.bytes (src.copySlice r.start (encodeBody t) r.start (r.stop-r.start)) =
      (e.sections[i]'w.bound).writeContent :=
  ⟨(w.window.exact m.coherent m.apart).2,(restored_window m src r ordered oldFit clear w.window).2⟩
end FixedOrigin.Relocations.Independent
#print axioms FixedOrigin.Relocations.Independent.OriginalWindow.readings
