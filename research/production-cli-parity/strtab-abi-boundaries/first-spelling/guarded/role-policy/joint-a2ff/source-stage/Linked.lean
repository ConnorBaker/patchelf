import Named
import ActiveRows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage
deriving instance ReflBEq for Span
deriving instance ReflBEq for ClassView.Section

structure Direct (src : ByteArray) (e edited : ElfFile) : Prop where
  mask : lostMappings e (placed src e edited) = none
  fits : layoutAlreadyValid (syncDtStrszInFile (placed src e edited)) = true
  width : ∀ ds, (placed src e edited).dynstr = some ds → ds.bytes.size < UInt64.size
  separate : (syncDtStrszInFile (placed src e edited)).spliceRegionsDisjoint
  geometry : ElectedGeometry (syncDtStrszInFile (placed src e edited))

structure Backed (t : ElfFile) where
  i : Fin t.sections.size
  record : ClassView.Section
  backed : t.sections[i].type ≠ Layout.ShType.SHT_NOBITS
  active : t.sections[i].type ≠ Layout.ShType.SHT_NULL
  extent : record.file = ⟨t.sections[i].offset.val,t.sections[i].encodedSize⟩

def Backed.bytes {t} (s : Backed t) := t.sections[s.i].writeContent
def NameFind {t} (table : Backed t) (spelling : String) (role : ClassView.Section) :=
  (electedView t).sections.find? (fun s => (StringTable.mk table.bytes).lookup s.name == some spelling.toUTF8) = some role

theorem linked (page : Option Nat) (src : ByteArray) (e edited : ElfFile) (ready : Direct src e edited) :
    let t := syncDtStrszInFile (placed src e edited)
    let v := electedView t
    let out := encodeEditWith page e edited (some src)
    ∀ (names dyn pool : Backed t) (n : Nat),
    v.sections[v.names]? = some names.record → names.record.kind = 3 →
    NameFind names ".dynamic" dyn.record → NameFind names ".dynstr" pool.record →
    dyn.record.kind = 6 → pool.record.kind = 3 → v.sections[dyn.record.link]? = some pool.record →
    dyn.record.file.len % v.format.dynamic.size = 0 → n < dyn.record.file.len/v.format.dynamic.size →
    (∀ i < n, (rowWords v.format dyn.bytes i).1 ≠ 0) → (rowWords v.format dyn.bytes n).1 = 0 →
    view out = .ok v ∧ v.dynamicStrings out =
      refStrings pool.bytes (Array.ofFn fun i : Fin n => rowWords v.format dyn.bytes i) := by
  intro t v out names dyn pool n ns nk fd fp dk pk link whole room live stop
  have election := elected page src e edited ready.mask ready.fits ready.width ready.separate ready.geometry
  have payload (r : Backed t) : r.record.file.bytes out = r.bytes := by
    rw [r.extent]
    exact section_window page src e edited ready.mask ready.fits ready.width ready.separate r.i r.i.isLt r.backed r.active
  have find (name : String) (r : Backed t) (h : NameFind names name r.record) :
      v.section out name = .ok r.record := by
    have res := named page src e edited name ready.mask ready.fits ready.width ready.separate ready.geometry
      names.i names.i.isLt names.record r.record ns nk names.backed names.active names.extent h
    rw [election] at res
    exact res
  have size : out.size = encodedFileSize t := by
    rw [show out = encode (placed src e edited) from direct_bytes _ _ _ _ ready.mask ready.fits]
    simp [encode_eq,prepLayoutForEncode,prepLayoutForEncodeWith,ready.fits,encodeBody_size_eq,t]
  have inside : dyn.record.file.within out.size := by
    rw [size,dyn.extent]
    exact decide_eq_true (section_end_le_encodedFileSize _ _ _ dyn.backed dyn.active)
  have read := activeRows v.format out dyn.bytes dyn.record.file n inside (payload dyn) whole room live stop
  refine ⟨election,?_⟩
  simp [View.dynamicStrings,find _ _ fd,find _ _ fp,dk,pk,link,read,payload pool, Bind.bind,Except.bind,Pure.pure,Except.pure]
end FirstStage
#print axioms FirstStage.linked
