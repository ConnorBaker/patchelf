import ProjectedObjects
import ObjectSupport
open Patchelf.Elf ClassView Encoder StoredNeeded
open VersionSupport FixedOrigin.Version
namespace FixedOrigin.Objects

theorem filled_nominal {src : ByteArray} (h : MetaClear t p n s.view) (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t) :
    MappedPathSet.pathObjects (src.copySlice p (encodeBody t) p n) s = MappedPathSet.pathObjects (encodeBody t) s ∧
    MappedPathSet.structuredObjects (src.copySlice p (encodeBody t) p n) s = MappedPathSet.structuredObjects (encodeBody t) s := by
  let dst := src.copySlice p (encodeBody t) p n
  have size : dst.size = (encodeBody t).size := fill_size old (by simpa only [encodeBody_size_eq] using room)
  have skip (tab : ClassView.Section) (i : Nat) (hp : (tab,i) ∈ s.view.sections.zipIdx)
      (kind : tab.kind = 2 ∨ tab.kind = 11) (j : Nat) (hj : j < tab.file.len/s.view.format.symbol.size) :
      MappedPathSet.structuredObject dst s i j = MappedPathSet.structuredObject (encodeBody t) s i j := by
    apply structuredObject_eq (encodeBody t) dst s s rfl rfl rfl i j
    intro selected found
    obtain ⟨bound,entry⟩ := Array.mem_zipIdx' hp
    have eq : selected = tab := by
      rw [Array.getElem?_eq_getElem bound] at found
      exact (Option.some.inj found).symm.trans entry.symm
    subst selected
    exact h.symbolFields old room tab i hp kind j hj
  have locations := objectLocations_eq true s.view (encodeBody t) dst size (256^s.view.format.word) false
    (MappedPathSet.structuredObject dst s) (MappedPathSet.structuredObject (encodeBody t) s)
    (h.fields old room) (h.symbolFields old room) skip
  dsimp only [dst] at locations
  exact ⟨by simp only [MappedPathSet.pathObjects]; rw [locations],structuredObjects_eq _ _ s s rfl skip⟩

def metaClear (t : ElfFile) (p n : Nat) (v : View) : Except String (PLift (MetaClear t p n v)) := do
  let ⟨headers⟩ ← ensure (v.sht.pos+v.sht.len ≤ encodedFileSize t ∧ Separate p n v.sht.pos v.sht.len)
    "restored gap covers object section headers"
  let ⟨rows⟩ ← ensure (v.sections.size*v.format.sectionTable.size ≤ v.sht.len) "short object section table"
  let ⟨symbols⟩ ← allFacts (P := fun (entry : ClassView.Section × Nat) =>
      entry.1.kind = 2 ∨ entry.1.kind = 11 →
        entry.1.file.pos+entry.1.file.len ≤ encodedFileSize t ∧ Separate p n entry.1.file.pos entry.1.file.len)
    (fun (tab,_) => ensure (tab.kind = 2 ∨ tab.kind = 11 →
      tab.file.pos+tab.file.len ≤ encodedFileSize t ∧ Separate p n tab.file.pos tab.file.len)
      "restored gap covers object symbols") v.sections.zipIdx.toList
  return ⟨⟨headers,rows,fun tab i mem kind => symbols (tab,i) (Array.mem_toList_iff.mpr mem) kind⟩⟩

def nominal (t : ElfFile) (s : PathNameSource) : Except String {objects //
    MappedPathSet.pathObjects (encodeBody t) s = .ok objects} := do
  let ⟨objects,got⟩ ← marked (planned t s)
  return ⟨objects,planned_actual.symm.trans got⟩

def nominalFilled (src : ByteArray) (t : ElfFile) (p n : Nat) (s : PathNameSource)
    (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t) : Except String {objects //
    MappedPathSet.pathObjects (src.copySlice p (encodeBody t) p n) s = .ok objects} := do
  let ⟨clear⟩ ← metaClear t p n s.view
  let ⟨objects,got⟩ ← nominal t s
  return ⟨objects,(filled_nominal clear old room).1.trans got⟩

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.nominalFilled
