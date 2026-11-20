import TypedFrame
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.Adapter
namespace Patchelf.Research.FittingSlot
structure SourceSize (e : ElfFile) (i : Nat) (n : Nat) : Prop extends PoolOwner e i where
  inside : i < e.sections.size
  length : (e.sections[i]'inside).encodedSize = n

theorem SourceSize.shape (q : SourceSize e i p.bytes.size) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (putPool e i p).sections.size) :
    let s := (putPool e i p).sections[k]'ht
    let old := e.sections[k]'hb
    s.type = old.type ∧ s.offset = old.offset ∧ s.encodedSize = old.encodedSize := by
  dsimp only
  by_cases eq : k = i
  · subst eq
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ hb ht]
    exact ⟨(q.typed hb).symm,rfl,q.length.symm⟩
  · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb eq ht]
    exact ⟨rfl,rfl,rfl⟩

theorem SourceSize.layout (q : SourceSize e i p.bytes.size) (valid : layoutAlreadyValid e = true) :
    layoutAlreadyValid (putPool e i p) = true := by
  obtain ⟨sep,head⟩ := (layoutAlreadyValid_iff e).mp valid
  apply (layoutAlreadyValid_iff _).mpr
  constructor
  · intro k hk j hj ne
    have bk : k < e.sections.size := by simpa [putPool] using hk
    have bj : j < e.sections.size := by simpa [putPool] using hj
    obtain ⟨ka,kb,kc⟩ := q.shape k bk hk
    obtain ⟨ja,jb,jc⟩ := q.shape j bj hj
    simpa only [ka,kb,kc,ja,jb,jc] using (show _ from sep k bk j bj ne)
  · intro k hk
    have bk : k < e.sections.size := by simpa [putPool] using hk
    obtain ⟨ka,kb,kc⟩ := q.shape k bk hk
    simpa only [ka,kb,kc,putPool,ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_sections_size] using (show _ from head k bk)

theorem SourceSize.lost (q : SourceSize e i p.bytes.size) : lostMappings e (putPool e i p) = none := by
  unfold lostMappings
  dsimp only
  split <;> rename_i h
  · exfalso
    rw [Array.any_eq_true] at h
    obtain ⟨k,hk,bad⟩ := h
    have ht : k < (putPool e i p).sections.size := by simpa using hk
    have hb : k < e.sections.size := by simpa [putPool] using ht
    have sizes := (q.shape k hb ht).2.2
    simp only [Array.getElem_mapIdx,Array.getElem?_eq_getElem hb,Option.any_some, sizes, Nat.lt_irrefl,decide_false, Bool.and_false,Bool.false_and,id_eq,Bool.false_eq_true] at bad
  · rfl

theorem SourceSize.untouchedSizes (q : SourceSize e i p.bytes.size) (k : Nat)
    (orig : e.sections[k]? = some old) (edited : (putPool e i p).sections[k]? = some new) :
    new.encodedSize = old.encodedSize := by
  obtain ⟨hb,rfl⟩ := Array.getElem?_eq_some_iff.mp orig
  obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp edited
  exact (q.shape _ hb ht).2.2


private theorem guard_none {α : Type} (b : Bool) (f : Unit → Option α) (bad : b = false) :
    ((guard b : Option Unit) >>= f) = none := by rw [bad]; rfl

theorem SourceSize.noPoolGrowth (q : SourceSize e i p.bytes.size) :
    PoolGrowth.extend? e (putPool e i p) = none := by
  unfold PoolGrowth.extend?
  rw [q.idx]
  change (e.sections[i]? >>= _) = none
  rw [Array.getElem?_eq_getElem q.inside]
  change ((putPool e i p).sections[i]? >>= _) = none
  have ht : i < (putPool e i p).sections.size := by simpa [putPool] using q.inside
  rw [Array.getElem?_eq_getElem ht]
  apply guard_none
  simp [(q.shape i q.inside ht).2.2]

theorem SourceSize.noDynamicGrowth (q : SourceSize e i p.bytes.size) (src : ByteArray)
    (idx : e.dynamicIdx = some k) (hb : k < e.sections.size) :
    coverDynamicGrowth? src e (putPool e i p) = none := by
  unfold coverDynamicGrowth?
  rw [idx]
  change (e.sections[k]? >>= _) = none
  rw [Array.getElem?_eq_getElem hb]
  change ((putPool e i p).sections[k]? >>= _) = none
  have ht : k < (putPool e i p).sections.size := by simpa [putPool] using hb
  rw [Array.getElem?_eq_getElem ht]
  apply guard_none
  simp [(q.shape k hb ht).2.2]

theorem SourceSize.sizeReaders (q : SourceSize e i p.bytes.size) (src out : ByteArray)
    (idx : e.dynamicIdx = some k) (hb : k < e.sections.size) :
    Patchelf.CLI.retainsDynamicSizeBytes src out e (putPool e i p) = true := by
  have ht : k < (putPool e i p).sections.size := by simpa [putPool] using hb
  unfold Patchelf.CLI.retainsDynamicSizeBytes
  simp only [idx,Array.getElem?_eq_getElem hb,Array.getElem?_eq_getElem ht,(q.shape k hb ht).2.2,
    Nat.le_refl,ite_true]
  rfl


theorem SourceSize.sync (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (coh : e.dynStrszCoherent) :
    syncDtStrszInFile (putPool e i p) = putPool e i p := by
  apply syncDtStrszInFile_eq_id
  intro ds st hd hs n hn tag
  have dynamic : (putPool e i p).dynamic = e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [q.toPoolOwner.content _ _ (by decide)]
  have ht : i < (putPool e i p).sections.size := by simpa [putPool] using q.inside
  have pool : (putPool e i p).dynstr = some p := by
    unfold ElfFile.dynstr
    rw [ElfFile.updateSectionContent_dynstrIdx _ _ _ q.header,q.idx]
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos ht]
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ q.inside ht]
  rw [pool] at hs
  cases hs
  exact (coh ds old (dynamic ▸ hd) orig n hn tag).trans sz

theorem SourceSize.encoded (q : SourceSize e i p.bytes.size) (src : ByteArray)
    (page : Option Nat) (idx : e.dynamicIdx = some k) (hb : k < e.sections.size)
    (orig : e.dynstr = some old) (sz : old.bytes.size = p.bytes.size)
    (coh : e.dynStrszCoherent) (valid : layoutAlreadyValid e = true) :
    encodeEditWith page e (putPool e i p) (some src) = encodeBody (putPool e i p) := by
  unfold encodeEditWith
  simp only [q.noPoolGrowth,Option.getD_none, Option.bind_some,q.noDynamicGrowth src idx hb,q.lost]
  unfold encodeWithTable
  rw [q.sync orig sz coh]
  simp [prepLayoutForEncodeWith,q.layout valid]

end Patchelf.Research.FittingSlot
