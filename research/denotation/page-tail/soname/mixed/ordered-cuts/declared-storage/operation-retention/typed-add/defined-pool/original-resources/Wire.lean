import Proposal
open Patchelf Elf ClassView CLI MappedPathSet Encoder Layout
namespace DefinedPool

/-- A useful resource before emission. Only later section writes can supersede
the bytes of the section we are reading. -/
def lastOwner (e : ElfFile) (i : Fin e.sections.size) : Prop :=
  e.sections[i.val].type ≠ ShType.SHT_NOBITS ∧ e.sections[i.val].type ≠ ShType.SHT_NULL ∧
  ∀ j : Fin e.sections.size, i<j → e.sections[j.val].type=ShType.SHT_NOBITS ∨
    e.sections[j.val].type=ShType.SHT_NULL ∨ IntervalDisjoint e.sections[j.val].offset.val
      (e.sections[j.val].offset.val+e.sections[j.val].encodedSize) e.sections[i.val].offset.val
      (e.sections[i.val].offset.val+e.sections[i.val].encodedSize)

instance : Decidable (lastOwner e i) := by unfold lastOwner; infer_instance

def storage (sec : Elf.Section) : Span := ⟨sec.offset.val,sec.encodedSize⟩

theorem materialized (e : ElfFile) (i : Fin e.sections.size) (last : lastOwner e i) :
    (storage e.sections[i.val]).bytes (encodeBody e)=e.sections[i.val].writeContent := by
  let sec := e.sections[i.val]
  have fit := section_end_le_encodedFileSize e i i.isLt last.1 last.2.1
  change (encodeBody e).extract sec.offset.val (sec.offset.val+sec.encodedSize)=sec.writeContent
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract,encodeBody_size_eq,Section_writeContent_size_eq,sec]; omega
  · intro n hn hn'
    have room : n<sec.encodedSize := by simpa only [Section_writeContent_size_eq] using hn'
    have h : Reader.readU8 (encodeBody e) (sec.offset.val+n)=Reader.readU8 sec.writeContent n := by
      rw [encodeBody_eq]
      apply readU8_lastSection e.sections _ i i.isLt last.1 last.2.1 _ _ n room
      · simpa only [splice_size,zeroBytes_size] using fit
      · exact fun j hj gt => last.2.2 ⟨j,hj⟩ gt
    have inside : sec.offset.val+n < (encodeBody e).size := by
      rw [encodeBody_size_eq]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left room _) fit
    simpa only [Reader.readU8,dif_pos inside,dif_pos hn',ByteArray.getElem_extract] using h

/-- The bytes the real placement returns on success, prior to scrubbing. -/
theorem returned (h : symbolExit src (encodeBody l)=.ok out) : out=encodeBody l := by
  unfold symbolExit at h
  cases a : ownedSectionSymbols src <;> simp [a,bind,Except.bind] at h
  next r =>
    cases b : ownedSectionSymbols (encodeBody l) <;> simp [b,need] at h
    split at h <;> simp_all [pure,Except.pure]

/-- Both wire areas are computed from original placement resources. This yields
all counted referents using ordinary section emission, with no reads of the output. -/
theorem Entry.rawReferents (q : Entry b e) (ds : StringTable) (raw : ByteArray) (l : ElfFile)
    (tableSec poolSec : Fin l.sections.size) (newIndex : Nat)
    (storageOld : ds.bytes=q.area.strings.bytes b)
    (tableLast : lastOwner l tableSec) (poolLast : lastOwner l poolSec)
    (oldTable : l.sections[tableSec.val].writeContent = q.area.table.bytes b)
    (oldPool : l.sections[poolSec.val].content = .strtab (chosenPool ds raw)) :
    (DefinitionArea.mk newIndex q.area.count (storage l.sections[tableSec.val])
      (storage l.sections[poolSec.val])).denote q.roles.view.format (encodeBody l) =
      .ok ⟨newIndex,q.area.table.bytes b,q.names⟩ := by
  have dsEq : (⟨q.area.strings.bytes b⟩ : StringTable)=ds := by cases ds; simp_all
  have names := q.counted
  rw [dsEq] at names
  have hits := retainedNames names (fun _ _ h => chosenLookup h raw)
  simp only [DefinitionArea.denote,materialized l tableSec tableLast,materialized l poolSec poolLast,oldTable]
  simp only [Section.writeContent,oldPool,hits,bind,Except.bind,pure,Except.pure]

end DefinedPool
