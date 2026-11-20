import OneReference
open Patchelf.Elf Patchelf.Elf.Encoder
namespace FirstStage

private theorem at_planned (src : ByteArray) (e edited : ElfFile) (fix : PoolGrowth.extend? e edited = none)
    (i : Nat) : (placed src e edited).contentAt (some i) = edited.contentAt (some i) := by
  simp only [ElfFile.contentAt,fixedSections src e edited fix]

theorem normalized (src : ByteArray) (e edited : ElfFile) (fixed : PoolGrowth.extend? e edited = none)
    (i j : Nat) (pool : StringTable) (rows : Array DynEntry)
    (sc : edited.contentAt (some i) = some (.strtab pool)) (dc : edited.contentAt (some j) = some (.dynamic rows)) :
    let b := placed src e edited
    let t := syncDtStrszInFile b
    b.dynstrIdx = some i → b.dynamicIdx = some j →
    ∀ (hi : i < t.sections.size) (hj : j < t.sections.size),
      t.sections[i].writeContent = pool.bytes ∧
      t.sections[j].writeContent = writeArray DynEntry.write (syncDtStrsz rows pool.bytes.size.toUInt64) := by
  intro b t pi dj hi hj
  have p : b.contentAt (some i) = some (.strtab pool) := (at_planned src e edited fixed i).trans sc
  have d : b.contentAt (some j) = some (.dynamic rows) := (at_planned src e edited fixed j).trans dc
  have ps : b.dynstr = some pool := by simp [ElfFile.dynstr,pi,p]
  have ds : b.dynamic = some rows := by simp [ElfFile.dynamic,dj,d]
  have ib : i < b.sections.size := by simpa only [t,syncDtStrszInFile_sections_size] using hi
  have orig : b.sections[i].content = .strtab pool := by simpa [ElfFile.contentAt,ib] using p
  have same := syncDtStrszInFile_sections_content_of_not_dynamic b i hi ib (by intro r; rw [orig]; simp)
  have target := syncDtStrszInFile_dynamic_synced b pool rows ps ds
  obtain ⟨k,idx,hk,content⟩ := ElfFile.dynamic_eq_some_elim t _ target
  rw [syncDtStrszInFile_dynamicIdx,dj] at idx
  cases idx
  constructor
  · unfold Section.writeContent
    rw [show t.sections[i].content = .strtab pool from same.trans orig]
  · unfold Section.writeContent; rw [content]
end FirstStage
#print axioms FirstStage.normalized
