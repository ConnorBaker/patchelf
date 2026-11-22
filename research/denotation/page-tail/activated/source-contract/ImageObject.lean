import Image
import RawDomain
import Actual
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.ImageObjects
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def loadedByte (b : SourceReads.File) (layers : List LoadPages) (addr : Nat) : Except String UInt8 := do
  let off ← initialOffset layers b.size addr
  return (off.bind b.byte).getD 0

/-- Successful original acquisition and equality at each initialized object-relative byte
    imply successful acquisition of the same sparse payload on the actual clean file. -/
def payload (r : Moved.Image src) (v w : View) (ls rs : List LoadPages) (s t : Span) :
    E {p // objectPayload v src ls s=.ok p ∧ objectPayload w r.clean rs t=.ok p} := do
  let ⟨p,old⟩ ← getRead (objectPayload v src ls s)
  let ⟨same⟩ ← demand (s.len=t.len) "changed object extent"
  let ⟨width⟩ ← demand (t.pos+t.len≤256^w.format.word) "object address width"
  let ⟨frame⟩ ← demand (∀ i : Fin s.len,
    some ((ObjectBlocks.value p i).getD 0)=(loadedByte r.file rs (t.pos+i)).toOption) "changed initialized object byte"
  return ⟨p,old,by
    rw [r.fileActual] at frame
    have eq i (hi : i<s.len) :
        (.ok ((ObjectBlocks.value p i).getD 0) : Except String UInt8) = LoadedFrame.readByte r.clean rs (t.pos+i) := by
      have h := frame ⟨i,hi⟩
      change some ((ObjectBlocks.value p i).getD 0) = (LoadedFrame.readByte r.clean rs (t.pos+i)).toOption at h
      cases e : LoadedFrame.readByte r.clean rs (t.pos+i) with
      | error => rw [e] at h; contradiction
      | ok b => rw [e] at h; exact congrArg Except.ok (Option.some.inj h)
    have acquired := (ObjectDomain.rawOnOriginal w r.clean rs t).2 ⟨width,by
      intro y lo hi
      have h := eq (y-t.pos) (by omega)
      rw [Nat.add_sub_of_le lo] at h
      unfold ObjectDomain.Readable
      unfold LoadedFrame.readByte at h
      cases found : initialOffset rs r.clean.size y with
      | error e => simp only [found,bind,Except.bind] at h; contradiction
      | ok a => rfl⟩
    cases dst : objectPayload w r.clean rs t with
    | error => rw [dst] at acquired; contradiction
    | ok value => exact congrArg Except.ok (eq_of_beq ((ObjectBlocks.actual_equality old dst).2 ⟨same,fun i hi => (ObjectBlocks.actual_reads old hi).symm.trans (eq i hi)⟩)).symm⟩
end Moved.ImageObjects
