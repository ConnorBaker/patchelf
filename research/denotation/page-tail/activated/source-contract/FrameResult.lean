import ImageRoster
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Image
/-- A licensed source assignment plus sparse, original and projected reads yields the
    actual written bytes and equal independently re-elected initial object observations. -/
def certified (src : ByteArray) (ws : Words) : E {out // DynamicRows.write src ws [] = .ok out ∧
    ∃ observed, initialObjects src=.ok observed ∧ initialObjects out=.ok observed} := do
  let ⟨license⟩ ← demand (Licensed src ws []) "incompatible source assignment"
  let ⟨some before,old⟩ ← getRead (pathNameSource src) | throw "missing source roles"
  let image : Image src := ⟨before,emit src ws,ws,old,rfl⟩
  let ⟨fresh,h⟩ ← image.reopen
  let ⟨seen,source,target⟩ ← Moved.ImageObjects.allAt image fresh h
  return ⟨image.clean,DynamicRows.write_useful license,seen,source,target⟩
end Moved.Image
