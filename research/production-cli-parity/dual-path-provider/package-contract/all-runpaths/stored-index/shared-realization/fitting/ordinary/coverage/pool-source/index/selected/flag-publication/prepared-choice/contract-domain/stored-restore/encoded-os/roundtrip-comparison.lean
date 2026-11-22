import LayoutWindow
import MovedHeaders
import OSReopen
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf Encoder ClassView Fields.Columns FixedOrigin.OS VersionSupport.MovedHeaders
namespace LayoutOS

abbrev Outcome (src out : ByteArray) := ∃ a b, osPathPayloads src = .ok a ∧
  osPathPayloads out = .ok b ∧ (a==b)=true

def forecast (t : ElfFile) := do
  let v ← projected t
  collect (encodedFileSize t) (window (encodedFileSize t) (writes t)) v.segments.toList #[]

theorem projectedOS (t : ElfFile) (coh : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint)
    (hdr : HeaderFields t) (seen : projected t = .ok v) :
    (osPathPayloads (encodeBody t)).map values = forecast t := by
  have fresh := (view_projected t coh apart hdr).trans seen
  rw [read fresh,encodeBody_size_eq]
  have win : (encodeBody t).extract = window (encodedFileSize t) (writes t) :=
    funext fun lo => funext fun hi => extract_eq t lo hi
  simp only [forecast,seen,win,bind,Except.bind]

def qualify (src : ByteArray) (t : ElfFile) : Except String (PLift (Outcome src (encodeBody t))) := do
  let ⟨old,source⟩ ← StoredNeeded.marked (osPathPayloads src)
  let ⟨coh⟩ ← I386Image.demand t.dynStrszCoherent "incoherent dynamic string size"
  let ⟨apart⟩ ← I386Image.demand t.spliceRegionsDisjoint "typed header/table overlays"
  let f := Format.mk true false
  let ⟨fmt,id⟩ ← StoredNeeded.marked (identify t.header.write)
  let ⟨same⟩ ← I386Image.demand (fmt=f) "layout format"
  let h := f.field t.header.write f.header 0
  let ⟨fields⟩ ← I386Image.demand (h .phoff=t.header.phoff.val ∧ h .shoff=t.header.shoff.val ∧
    h .phnum=t.phdrs.size ∧ h .shnum=t.sections.size ∧ h .phentsize=Layout.phdrSize ∧
    h .shentsize=Layout.shdrSize) "layout header counts"
  let ⟨v,seen⟩ ← StoredNeeded.marked (projected t)
  let ⟨ys,done⟩ ← StoredNeeded.marked (collect (encodedFileSize t)
    (window (encodedFileSize t) (writes t)) v.segments.toList #[])
  let ⟨agree⟩ ← I386Image.demand (ys=values old) "OS program payload changed"
  have predicted := projectedOS t coh apart ⟨id.trans (congrArg Except.ok same),fields⟩ seen
  return ⟨published (by rw [source]; rfl) (by simpa only [forecast,seen,bind,Except.bind,done,agree] using predicted)⟩

end LayoutOS
