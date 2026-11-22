import StorageBacking
import GrowingWords
import Image
open Patchelf Elf CLI Encoder ClassView MappedPathSet StoredNeeded PoolSource
namespace DynamicStorage

private abbrev Bounded (n : Nat) := {ws : Words // ∀ w∈ws, w.1.pos+w.2.size≤n}
private def store (ws : Bounded n) (i : Nat) (b : ByteArray) : Bounded n :=
  if h : i+b.size≤n then ⟨(⟨i,b.size⟩,b)::ws.1,by
    intro w hw
    rcases List.mem_cons.mp hw with same|old
    · exact same ▸ h
    · exact ws.2 w old⟩ else ws

private theorem store_eq (ws : Bounded n) (p : Nat) (b : ByteArray) :
    emit (zeroBytes n) (store ws p b).1=splice (emit (zeroBytes n) ws.1) p b := by
  have size : (emit (zeroBytes n) ws.1).size=n := by simp
  simp only [store,splice,size]
  split
  · change oneCopy (emit (zeroBytes n) ws.1) p b=_
    unfold oneCopy
    rw [size,Nat.min_eq_left (by omega)]
  · rfl

private def schedule (src : ByteArray) (layout : ElfFile) (d : Nat) (placed : Elf.Section)
    (extent : Nat) (extra orig : Span) : Bounded (encodedFileSize layout) :=
  let initial := headerWrites layout store ⟨[],by simp⟩
  let descriptor := {toShdr placed with size := ⟨extent⟩}
  let directory := store initial (layout.header.shoff.val+d*Layout.shdrSize) descriptor.write
  layout.sections.foldl (sectionWrite store) (store directory extra.pos (orig.bytes src))

private theorem render (src : ByteArray) (tree : ElfFile) (d : Nat) (sec : Elf.Section)
    (n : Nat) (extra orig : Span) :
    emit (zeroBytes (encodedFileSize tree)) (schedule src tree d sec n extra orig).1 =
      emission src tree d sec n extra orig := by
  let φ := fun (ws : Bounded (encodedFileSize tree)) => emit (zeroBytes (encodedFileSize tree)) ws.1
  unfold schedule emission
  change φ (tree.sections.foldl _ _) = tree.sections.foldl _ _
  rw [←Array.foldl_hom φ (g₁:=sectionWrite store) (g₂:=sectionWrite splice)]
  · simp only [φ,headerWrites,store_eq]
    rfl
  · intro q sec
    unfold sectionWrite
    split <;> simp only [φ,store_eq]

abbrev StorageResult (src : ByteArray) (s : PathNameSource) (tree : ElfFile) (d : Nat) (reads : List Span) :=
  {m : Moved.Image src // m.before=s ∧ encodePathStorage src s tree d reads=.ok m.clean ∧
    ∀ w∈m.combinedWords,w.1.pos+w.2.size≤m.base.size}

private def plain (src : ByteArray) (s : PathNameSource) (old : pathNameSource src=.ok (some s))
    (tree : ElfFile) (d : Nat) (reads : List Span) (eq : encodePathStorage src s tree d reads=.ok (encodeBody tree)) :
    StorageResult src s tree d reads :=
  ⟨⟨s,zeroBytes (encodedFileSize tree),encodeBody tree,ImageEncoding.assignments tree,old,ImageEncoding.render tree⟩,
    rfl,eq,by simpa only [zeroBytes_size] using ImageEncoding.inRange tree⟩

/-- The two registered storage alternatives use the same source roles and the encoder's actual ordered writes. -/
def staged (src : ByteArray) (s : PathNameSource) (old : pathNameSource src=.ok (some s))
    (tree : ElfFile) (d : Nat) (reads : List Span) : E (StorageResult src s tree d reads) := do
  let ⟨sec,source⟩ ← stored s.view.sections[d]?
  let ⟨placed,selected⟩ ← stored tree.sections[d]?
  let active := placed.encodedSize
  let tail : Span := ⟨sec.file.pos+active,sec.file.len-active⟩
  if short : (sec.kind != 6 || tail.len == 0 || !reads.any tail.overlaps)=true then
    return plain src s old tree d reads (by unfold encodePathStorage; simp only [source,selected]
                                            change (if _ then _ else _) = _; rw [if_pos short]; rfl)
  else
    let ⟨objects,elected⟩ ← marked (pathObjects src s)
    let ends := endsAt src s d sec.addr objects
    let endAt := dynamicStorageEnd active ends
    if same : endAt=active then
      have fit := ((covers active active ends).mp (Nat.le_of_eq same)).2
      return plain src s old tree d reads (incumbent src s tree d sec placed objects source selected elected fit reads)
    else
      let extent := Layout.roundUp endAt Layout.dynEntrySize
      let extra : Span := ⟨placed.offset.val+active,extent-active⟩
      let orig : Span := ⟨sec.file.pos+active,extra.len⟩
      let ⟨fit⟩ ← I386Image.demand (extent≤sec.file.len ∧ orig.within src.size=true ∧ extra.within (encodedFileSize tree)=true) "source or destination bounds"
      let ⟨clearance⟩ ← I386Image.demand ([⟨0,Layout.ehdrSize⟩,⟨tree.header.phoff.val,tree.phdrs.size*Layout.phdrSize⟩,
        ⟨tree.header.shoff.val,tree.sections.size*Layout.shdrSize⟩].any extra.overlaps=false ∧ clear extra tree.sections=true) "overlapping typed writes"
      let ⟨origins⟩ ← I386Image.demand ((extra.pos == orig.pos || orig.bytes src == extra.bytes src)=true) "different source origins"
      let out := emission src tree d placed extent extra orig
      let ws := schedule src tree d placed extent extra orig
      have accepts := extended src s tree d sec placed reads objects source selected elected
        (Bool.eq_false_iff.mpr short) endAt rfl same extent rfl extra orig rfl rfl fit clearance.1 clearance.2 origins
      return ⟨⟨s,zeroBytes (encodedFileSize tree),out,ws.1,old,(render ..).symm⟩,rfl,accepts.1,
        by simpa only [zeroBytes_size] using ws.2⟩

end DynamicStorage
