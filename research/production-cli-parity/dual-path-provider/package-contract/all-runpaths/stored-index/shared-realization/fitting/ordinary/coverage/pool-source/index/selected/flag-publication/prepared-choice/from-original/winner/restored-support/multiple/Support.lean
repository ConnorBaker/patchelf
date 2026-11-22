import Ownership
import Window
import NativeHeaderFrame
open Patchelf Elf FileTrailer RestoreGrow Research.ProductionInsertion
namespace Restored
/-- Bounded physical windows already read in the validated raw file. SHT_NULL
    payload outside these windows has no structural observation. -/
structure Support (raw out : ByteArray) (own : FileTrailer.Ownership) : Prop where
  grows : raw.size≤out.size
  read : ∀ p n, p+n≤raw.size → (p+n≤64 ∨ ∃ z∈own.ranges, z.start≤p ∧ p+n≤z.stop) →
    out.extract p (p+n)=raw.extract p (p+n)

theorem Support.initial (raw : ByteArray) (own : FileTrailer.Ownership) : Support raw raw own :=
  ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩

theorem Support.append (s : Support raw b own) (tail : ByteArray) : Support raw (b++tail) own :=
  ⟨by simpa using Nat.le_trans s.grows (show b.size≤b.size+tail.size from by omega),
    fun p n h k => (prefix_window tail (Nat.le_trans h s.grows)).trans (s.read p n h k)⟩

theorem Support.copy (s : Support raw b own) (site : CopyAt src b r) (head : 64≤r.start)
    (free : own.ranges.any (fun z => r.start<z.stop && z.start<r.stop)=false) :
    Support raw (patched src b r) own := by
  refine ⟨(patched_size site).symm ▸ s.grows,?_⟩
  intro p n bounded scope
  apply Eq.trans (window site ?_) (s.read p n bounded scope)
  rcases scope with header | ⟨z,mem,left,right⟩
  · exact Or.inr (Or.inl (by omega))
  · simp at free
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp mem
    have hits := free i hi
    rw [eq] at hits
    unfold Apart
    omega

theorem headerOf (p : parse b=.ok pe) : Parse.parseHeader b=.ok pe.elf.header := by
  cases head : Parse.parseHeader b with
  | error e => simp [parse,parseImage,head,bind,Except.bind] at p
  | ok h =>
    let e : ElfFile := ⟨h,programs b h,sectionsFromShdrs b (rows b h)⟩
    have im : parseImage b=.ok e := by simp only [parseImage,head,bind,Except.bind,pure,Except.pure,e]
    have id : pe.elf=e := by
      unfold parse at p
      simp only [im,bind,Except.bind] at p
      split at p
      · cases p; rfl
      · exfalso;repeat' first | split at p | contradiction
    rw [id]

theorem Support.valid (pe : ParsedElf) (s : Support a b (ownership a pe.elf))
    (parsed : parse a=.ok pe) (head : Parse.parseHeader a=.ok pe.elf.header)
    (ok : validateBytes a=.ok ()) : validateBytes b=.ok () := by
  let h := pe.elf.header
  obtain ⟨headerBound,pb,sb⟩ := Parse.header_ranges head
  have size := s.grows
  have fresh := Parse.header_growth head s.grows (s.read 0 64 headerBound (.inl (by decide)))
  have backed := (validateImageSections_iff a pe.elf).mp (by simpa only [validateBytes,parsed] using ok)
  have phSize : h.phentsize.toNat=56 := pe.isValid.header_counts.2.2.1
  have shSize : h.shentsize.toNat=64 := pe.isValid.header_counts.2.2.2.1
  have rowWindow (pos count width i : Nat) (hi : i<count) (endOK : pos+count*width≤a.size)
      (owned : count*width≠0 → ⟨pos,pos+count*width⟩ ∈ (ownership a pe.elf).ranges) :
      b.extract (pos+i*width) (pos+i*width+width)=a.extract (pos+i*width) (pos+i*width+width) := by
    by_cases zero : width=0
    · simp [zero]
    have endRow := Nat.mul_le_mul_right width (show i+1≤count by omega)
    simp only [Nat.add_mul,Nat.one_mul] at endRow
    exact s.read _ _ (by omega) (.inr ⟨_,owned (Nat.mul_ne_zero (by omega) zero),by simp,by simp;omega⟩)
  apply preserve ok head fresh s.grows
  · apply Array.ext
    · simp [programs]
    · intro i hi _
      have k : i<h.phnum.toNat := by simpa [programs,h] using hi
      have span := rowWindow _ _ _ _ k pb (fun nz => (ranges ..).mpr (Or.inr (Or.inl (by
        change _ ∧ _ = Interval.mk h.phoff.val (h.phoff.val+h.phnum.toNat*h.phentsize.toNat)
        rw [phSize];exact ⟨nz,rfl⟩))))
      unfold programs
      simp only [Decode.decodePhdrs_getElem]
      have ki : i<pe.elf.header.phnum.toNat := k
      rw [decodePhdr_eq_slice _ _ (by omega),decodePhdr_eq_slice a _ (by omega),span]
  · apply Array.ext
    · simp [rows]
    · intro i hi _
      have k : i<h.shnum.toNat := by simpa [rows,h] using hi
      have span := rowWindow _ _ _ _ k sb (fun nz => (ranges ..).mpr (Or.inr (Or.inr (Or.inl (by
        change _ ∧ _ = Interval.mk h.shoff.val (h.shoff.val+h.shnum.toNat*h.shentsize.toNat)
        rw [shSize];exact ⟨nz,rfl⟩)))))
      unfold rows
      simp only [Decode.decodeShdrs_getElem]
      have ki : i<pe.elf.header.shnum.toNat := k
      rw [decodeShdr_eq_slice _ _ (by omega),decodeShdr_eq_slice a _ (by omega),span]
  · intro r mem live
    unfold sectionFromShdr
    congr 1
    apply decodeSectionContent_frame _ _ _ _ rfl rfl
    intro data
    by_cases zero : r.size.val=0
    · simp [Reader.readBytes,zero]
    · obtain ⟨i,hi,er⟩ := Array.getElem_of_mem mem
      subst r
      exact (s.read _ _ (backed.2.2.1 i hi live data zero)
        (.inr ⟨_,(ranges ..).mpr (.inr (.inr (.inr (.inl ⟨_,mem,live,data,zero,rfl⟩)))),Nat.le_refl _,Nat.le_refl _⟩)).symm
end Restored
