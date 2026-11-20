import NeededHeaders
import NeededDynamicPlan
import NeededQuality

namespace Patchelf.Research.NeededValidation
open Elf Elf.Layout StoredNeeded ClassView

def file (b : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs b h.phoff.val h.phnum.toNat,
    sectionsFromShdrs b (Decode.decodeShdrs b h.shoff.val h.shnum.toNat)⟩

def poolLimit (e : ElfFile) := (e.dynstr.map (·.bytes.size)).getD 0

def sectionRoom (src : ByteArray) (ws : Words) (limit : Nat) (sh : SectionHeader) : Prop :=
  if sh.type = ShType.SHT_DYNAMIC then StoredRows.RowPlan src ws sh.offset.val (sh.size.val/16) limit
  else if sh.type = ShType.SHT_STRTAB ∨ sh.type = ShType.SHT_DYNSYM ∨ sh.type = ShType.SHT_GNU_VERSYM then
    Licensed src ws [⟨sh.offset.val,sh.size.val⟩]
  else True

instance : Decidable (sectionRoom src ws limit sh) := by unfold sectionRoom; split <;> first | infer_instance | split <;> infer_instance

private theorem content (room : sectionRoom src ws limit sh) :
    ContentChange limit (decodeSectionContent src sh) (decodeSectionContent (emit src ws) sh) := by
  by_cases dy : sh.type = ShType.SHT_DYNAMIC
  · obtain ⟨b,hb,tags,bounds⟩ := StoredRows.realize (by simpa [sectionRoom,dy] using room)
    have notNo : sh.type ≠ ShType.SHT_NOBITS := by rw [dy]; decide
    have notStr : sh.type ≠ ShType.SHT_STRTAB := by rw [dy]; decide
    simpa only [decodeSectionContent,notNo,notStr,dy,dite_false,dite_true,Layout.dynEntrySize,hb] using
      ContentChange.dynamic tags bounds
  · by_cases st : sh.type = ShType.SHT_STRTAB ∨ sh.type = ShType.SHT_DYNSYM ∨ sh.type = ShType.SHT_GNU_VERSYM
    · have l : Licensed src ws [⟨sh.offset.val,sh.size.val⟩] := by simpa [sectionRoom,dy,st] using room
      have eq := ProductionInsertion.decodeSectionContent_frame (emit src ws) src sh sh rfl rfl
        (fun _ => emit_read (s := ⟨sh.offset.val,sh.size.val⟩) l (List.mem_singleton_self _))
      rw [eq]; exact .same _
    · by_cases no : sh.type = ShType.SHT_NOBITS
      · simp only [decodeSectionContent,no,dite_true]; exact .same _
      · obtain ⟨a,b,c⟩ : sh.type ≠ ShType.SHT_STRTAB ∧ sh.type ≠ ShType.SHT_DYNSYM ∧ sh.type ≠ ShType.SHT_GNU_VERSYM := by
          exact ⟨fun h => st (.inl h), fun h => st (.inr (.inl h)), fun h => st (.inr (.inr h))⟩
        simp only [decodeSectionContent,no,dy,a,b,c,dite_false]
        apply ContentChange.raw
        simp only [Reader.readBytes,ByteArray.size_extract,emit_size]

def Ready (src : ByteArray) (ws : Words) (h : ElfHeader) : Prop :=
  Parse.parseHeader src = .ok h ∧ validateElfFile (file src h) = .ok () ∧
  Licensed src ws (metadataSpans h) ∧
  ∀ sh ∈ (Decode.decodeShdrs src h.shoff.val h.shnum.toNat).toList,
    sectionRoom src ws (poolLimit (file src h)) sh

private def withSections (b : ByteArray) (h : ElfHeader) (ph : Array ProgramHeader) (ss : Array SectionHeader) : ElfFile :=
  ⟨h,ph,sectionsFromShdrs b ss⟩

private theorem sameHeaders (a b : ByteArray) (h : ElfHeader) (ph : Array ProgramHeader) (ss : Array SectionHeader)
    (lim : Nat) (limitFits : ∀ p, (withSections a h ph ss).dynstr = some p → lim ≤ p.bytes.size)
    (payload : ∀ sh ∈ ss.toList, ContentChange lim (decodeSectionContent a sh) (decodeSectionContent b sh)) :
    Transfer (withSections a h ph ss) (withSections b h ph ss) lim := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,limitFits⟩
  · simp only [withSections,sectionsFromShdrs,Array.size_map]
  · intro i hf he; simp only [withSections,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
  · intro i hf he; simp only [withSections,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
  · intro i hf he; simp only [withSections,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
  · intro i hf he
    simp only [withSections,sectionsFromShdrs,Array.getElem_map,sectionFromShdr]
    exact payload _ (Array.mem_toList_iff.mpr (Array.getElem_mem ..))

private theorem transfer (ready : Ready src ws h) :
    Transfer (file src h) (file (emit src ws) h) (poolLimit (file src h)) := by
  have rows := headers ready.2.2.1
  change Transfer (withSections src h (Decode.decodePhdrs src _ _) (Decode.decodeShdrs src _ _))
    (withSections (emit src ws) h (Decode.decodePhdrs (emit src ws) _ _) (Decode.decodeShdrs (emit src ws) _ _)) _
  rw [rows.1,rows.2]
  apply sameHeaders
  · intro p hp
    change (file src h).dynstr = some p at hp
    simp [poolLimit,hp]
  · exact fun sh hs => content (ready.2.2.2 sh hs)

theorem admitted (r : Ready src ws h) :
    ∃ pe, parse (emit src ws) = .ok pe ∧ validateElfFile pe.elf = .ok () := by
  have w := transfer r
  have good := w.accepted r.2.1
  have v := ((ProductionInsertion.validate_iff _).mp good).1.toIsValid
  refine ⟨⟨file (emit src ws) h,v⟩,?_,good⟩
  simp only [parse,header r.2.2.1 r.1,Bind.bind,Except.bind]
  exact dif_pos v

theorem bytes_valid (r : Ready src ws h) : validateBytes (emit src ws) = .ok () := by
  obtain ⟨pe,hp,hv⟩ := admitted r
  simpa [validateBytes,hp] using hv

end Patchelf.Research.NeededValidation
