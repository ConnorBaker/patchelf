import VisibleHeader
import OSReopen
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf Encoder ClassView Fields.Columns FixedOrigin.OS
namespace LayoutOS

abbrev Outcome (src out : ByteArray) := ∃ a b, osPathPayloads src = .ok a ∧
  osPathPayloads out = .ok b ∧ (a==b)=true

abbrev projected (t : ElfFile) := viewRows (head t) (programs t) (sections t)
  (encodedFileSize t) t.header.phoff.val t.header.shoff.val

def HeaderFields (t : ElfFile) : Prop :=
  let f := Format.mk true false
  let h := f.field (head t) f.header 0
  identify (head t)=.ok f ∧ h .phoff=t.header.phoff.val ∧ h .shoff=t.header.shoff.val ∧
  h .phnum=t.phdrs.size ∧ h .shnum=t.sections.size ∧ h .phentsize=Layout.phdrSize ∧
  h .shentsize=Layout.shdrSize

def forecast (t : ElfFile) := do
  let v ← projected t
  collect (encodedFileSize t) (window (encodedFileSize t) (writes t)) v.segments.toList #[]

theorem projectedOS (t : ElfFile) (visible : properties t) (hdr : HeaderFields t)
    (seen : projected t = .ok v) :
    (osPathPayloads (encodeBody t)).map values = forecast t := by
  obtain ⟨head_eq,prog,sect⟩ := typedWindows t visible
  obtain ⟨id,po,so,pn,sn,ps,ss⟩ := hdr
  have fresh := (viewEncodedRows _ _ _ _ _ _ _ _ _ _ _ _ (encodeBody_size_eq t) head_eq id
    (by decide) (encodedFileSize_ge_ehdr t) prog sect po so pn sn ps ss (by decide) (by decide)).trans seen
  rw [read fresh,encodeBody_size_eq]
  have win : (encodeBody t).extract = window (encodedFileSize t) (writes t) :=
    funext fun lo => funext fun hi => extract_eq t lo hi
  simp only [forecast,seen,win,bind,Except.bind]

def qualify (src : ByteArray) (t : ElfFile) : Except String (PLift (Outcome src (encodeBody t))) := do
  let ⟨old,source⟩ ← StoredNeeded.marked (osPathPayloads src)
  let ⟨visible⟩ ← I386Image.demand (properties t) "typed header/table shadows"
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
  have predicted := projectedOS t visible ⟨id.trans (congrArg Except.ok same),fields⟩ seen
  return ⟨published (by rw [source]; rfl) (by simpa only [forecast,seen,bind,Except.bind,done,agree] using predicted)⟩

end LayoutOS
