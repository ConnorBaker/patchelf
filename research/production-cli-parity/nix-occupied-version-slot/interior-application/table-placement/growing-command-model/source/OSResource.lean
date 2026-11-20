import OSReopen
import FilledView
open Patchelf.Elf Patchelf.Elf.ClassView Encoder
namespace FixedOrigin.OS
def Outcome (src out : ByteArray) := ∃ a b, osPathPayloads src = .ok a ∧
  osPathPayloads out = .ok b ∧ (a == b) = true

structure Resource (src : ByteArray) (t : ElfFile) (p n : Nat) (m : PlannedView t) where
  old : Slices
  readOld : osPathPayloads src = .ok old
  projection : collect (encodedFileSize t) (Payload.plannedWindow t) m.v.segments.toList #[] = .ok (values old)
  geometry : ViewClear t p n
  free : Clear m.v p n

def capture (src : ByteArray) (t : ElfFile) (p n : Nat) (m : PlannedView t) :
    Except String (Resource src t p n m) := do
  let ⟨old,readOld⟩ ← StoredNeeded.marked (osPathPayloads src)
  let ⟨new,readNew⟩ ← StoredNeeded.marked (collect (encodedFileSize t) (Payload.plannedWindow t) m.v.segments.toList #[])
  if h : new = values old then
    if geom : ViewClear t p n then
      if clear : Clear m.v p n then
        return ⟨old,readOld,readNew.trans (congrArg Except.ok h),geom,clear⟩
      throw "source hole crosses selected OS program"
    throw "source hole crosses view metadata"
  throw "OS program payload changed"

theorem Resource.retained {src out : ByteArray} {t : ElfFile} {p n} {m : PlannedView t}
    (r : Resource src t p n m) (fit : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t)
    (shape : out = encodeBody t ∨ out = src.copySlice p (encodeBody t) p n) : Outcome src out := by
  have seen : view out = .ok m.v := by
    rcases shape with rfl | rfl
    · exact m.seen
    · exact (m.filled src fit room r.geometry).1
  exact published (by rw [r.readOld]; rfl)
    ((filled seen shape fit room r.free).trans r.projection)
end FixedOrigin.OS
#print axioms FixedOrigin.OS.Resource.retained
