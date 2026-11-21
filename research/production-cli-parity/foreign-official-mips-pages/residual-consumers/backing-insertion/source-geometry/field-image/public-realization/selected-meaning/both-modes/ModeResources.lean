import SourceLayout
import FinishMeaning
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
/-- Every positive-width ELF word holds both path tags; no extra source check. -/
theorem rows_mode (h : SourceLayout o b text refs page) (mode : Nat)
    (tag : mode=15 ∨ mode=29) :
    RowRights o.f b.size (o.base o.tableRow) (o.base o.sizeRow) (o.base o.pathRow)
      (o.move b text).addr (o.move b text).payload.size mode o.pool.file.len := by
  obtain ⟨tab,sz,path,value⟩ := h.rows
  refine ⟨tab,sz,?_,value⟩
  unfold Fits at path ⊢
  refine ⟨path.1,path.2.1,?_⟩
  have lower : 256 ≤ 256^(o.f.dynamic.locate Slot.tag (o.base o.pathRow)).len := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 256) path.1
  rcases tag with rfl|rfl <;> omega
abbrev changedMode (mode : Nat) (refs : Array (Nat × ByteArray)) (text : ByteArray) :=
  setPathRefs mode (some text) refs
def FinishesMode (mode : Nat) (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (finish : ByteArray → Except String ByteArray) :=
  ∀ (w : View) (out : ByteArray), view out=.ok w → repairMipsRldMap o.v b w out=.ok out →
    w.dynamicStrings out=.ok (changedMode mode refs (visibleText text)) →
    requestedCString out ((o.move b text).file.pos+o.pool.file.len) text=.ok (visibleText text) →
    runtimeStrings w out=.ok (changedMode mode refs (visibleText text)) → Opaque o.v w b out → finish out=.ok out
end Patchelf.Research.Growth
