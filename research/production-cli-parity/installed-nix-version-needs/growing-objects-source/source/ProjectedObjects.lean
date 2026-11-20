import ObjectInterpreter
import PlannedField
open Patchelf.Elf ClassView Encoder
open VersionSupport
namespace FixedOrigin.Objects

def plannedRead (t : ElfFile) (v : View) := Payload.plannedField t v.format

def planned (t : ElfFile) (s : PathNameSource) :=
  acquire (encodedFileSize t) (plannedRead t s.view) s

theorem planned_actual : planned t s = MappedPathSet.pathObjects (encodeBody t) s := by
  rw [← acquire_actual,encodeBody_size_eq]
  have h : plannedRead t s.view = s.view.format.field (encodeBody t) :=
    funext fun schema => funext fun base => funext fun slot => (Payload.plannedField_eq t _ schema base slot).symm
  exact congrArg (fun read => acquire (encodedFileSize t) read s) h

theorem planned_markers : markers (plannedRead t s.view) s = MappedPathSet.structuredObjects (encodeBody t) s := by
  rw [← markers_actual]
  have h : plannedRead t s.view = s.view.format.field (encodeBody t) :=
    funext fun schema => funext fun base => funext fun slot => (Payload.plannedField_eq t _ schema base slot).symm
  rw [h]

structure MetaClear (t : ElfFile) (p n : Nat) (v : View) : Prop where
  headers : v.sht.pos+v.sht.len ≤ encodedFileSize t ∧ Separate p n v.sht.pos v.sht.len
  rows : v.sections.size*v.format.sectionTable.size ≤ v.sht.len
  symbols : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → tab.kind = 2 ∨ tab.kind = 11 →
    tab.file.pos+tab.file.len ≤ encodedFileSize t ∧ Separate p n tab.file.pos tab.file.len

theorem field_clear {t : ElfFile} {src : ByteArray} {f : Format} {area : Span} {schema : Schema} {base p n : Nat} (h : area.pos+area.len ≤ encodedFileSize t)
    (clear : Separate p n area.pos area.len)
    (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t)
    (lo : area.pos ≤ base) (hi : base+schema.size ≤ area.pos+area.len) :
    f.field (src.copySlice p (encodeBody t) p n) schema base = f.field (encodeBody t) schema base := by
  funext slot
  have bounds := schema.locate_bounds base slot
  have fit : area.pos+area.len ≤ (encodeBody t).size := by simpa only [encodeBody_size_eq] using h
  have new : p+n ≤ (encodeBody t).size := by simpa only [encodeBody_size_eq] using room
  exact area.read_congr (fill_window old new fit clear) fit (fill_size old new) f _ _ (by omega) (by omega)

theorem MetaClear.fields {src : ByteArray} (h : MetaClear t p n v) (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t)
    (i : Nat) (valid : v.sections[i]?.isSome = true) :
    v.format.field (src.copySlice p (encodeBody t) p n) v.format.sectionTable (v.shBase i) =
      v.format.field (encodeBody t) v.format.sectionTable (v.shBase i) := by
  have lt : i < v.sections.size := by simpa using valid
  have bound := Nat.mul_le_mul_right v.format.sectionTable.size (Nat.succ_le_of_lt lt)
  simp only [Nat.succ_mul] at bound
  exact field_clear h.headers.1 h.headers.2 old room (by simp [View.shBase]) (by
    dsimp [View.shBase]; have := h.rows; omega)

theorem MetaClear.symbolFields {src : ByteArray} (h : MetaClear t p n v) (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t)
    (tab : ClassView.Section) (i : Nat) (mem : (tab,i) ∈ v.sections.zipIdx) (kind : tab.kind = 2 ∨ tab.kind = 11)
    (j : Nat) (inside : j < tab.file.len/v.format.symbol.size) :
    v.format.field (src.copySlice p (encodeBody t) p n) v.format.symbol (tab.file.pos+j*v.format.symbol.size) =
      v.format.field (encodeBody t) v.format.symbol (tab.file.pos+j*v.format.symbol.size) := by
  have bound := Nat.le_trans (Nat.mul_le_mul_right v.format.symbol.size (Nat.succ_le_of_lt inside))
    (Nat.div_mul_le_self tab.file.len v.format.symbol.size)
  simp only [Nat.succ_mul] at bound
  exact field_clear (h.symbols tab i mem kind).1 (h.symbols tab i mem kind).2 old room (by omega) (by omega)

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.planned_actual
