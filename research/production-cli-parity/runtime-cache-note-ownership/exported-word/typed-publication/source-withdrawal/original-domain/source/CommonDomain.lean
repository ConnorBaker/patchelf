import RoleCommonSource
import ReadDomain
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder
namespace Patchelf.Research.WatchedPublication
open UniformNotes FreshPath MappedWire

structure CommonShape (src : ByteArray) (t : ElfFile) (target : View) where
  v : View
  seen : view src = .ok v
  original : Shape v src.size (raw v src v.pht.pos)
  planned : Shape target (encodedFileSize t) (ph target (phtWire t))

theorem Original.common (s : Original src mode text q keys) (b : UInt8)
    (k : CommonShape src s.2.grow.source.placement s.2.grow.mapped.hdr.v) :
    ∃ x, roleCommon src mode text q keys b = .ok x ∧ x.1 = encodeBody s.2.grow.source.placement := by
  obtain ⟨r,selected,placed⟩ := Original.useful s b
  let hdr := s.2.grow.mapped.hdr
  have geometry : HeaderShape r.2.2.2.path.placed hdr.v := by
    rw [placed]; exact ⟨⟨hdr.fmt,hdr.fields⟩,hdr.projected,hdr.origin,hdr.width⟩
  have coherent : r.2.2.2.path.placed.dynStrszCoherent := placed.symm ▸ hdr.coherent
  have separate : r.2.2.2.path.placed.spliceRegionsDisjoint := placed.symm ▸ hdr.separate
  obtain ⟨h,header,vs⟩ := header_ready geometry coherent separate
  have target : Shape h.v (encodedFileSize r.2.2.2.path.placed) (ph h.v (phtWire r.2.2.2.path.placed)) := by
    rw [vs,placed]; exact k.planned
  obtain ⟨x,got,bytes⟩ := RoleCommonSource.common_of selected header k.seen k.original target
  exact ⟨x,got,bytes.trans (congrArg encodeBody placed)⟩

def readCommonSource (src : ByteArray) (mode : Bool) (text : String) (q : Span) (keys : CacheWord.Keys) :
    Except String ((s : Original src mode text q keys) × CommonShape src s.2.grow.source.placement s.2.grow.mapped.hdr.v) := do
  let s ← readOriginal src mode text q keys
  let ⟨v,seen⟩ ← marked (view src)
  let orig ← shape v src.size (raw v src v.pht.pos)
  let t := s.2.grow.source.placement
  let hdr := s.2.grow.mapped.hdr
  let out ← shape hdr.v (encodedFileSize t) (ph hdr.v (phtWire t))
  return ⟨s,v,seen,orig,out⟩
end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.Original.common
