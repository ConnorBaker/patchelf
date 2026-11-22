import ValidHole
import OwnedReads
open Patchelf Elf ClassView FileTrailer
namespace Restored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem appendCopy (src b : ByteArray) (p n : Nat) :
    src.copySlice p b b.size n = b ++ src.extract p (p+n) := by
  simp [ByteArray.copySlice_eq_append]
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

theorem patchedGrowth (pe : ParsedElf) (tail : ByteArray) (placed : CopyAt src (body++tail) r)
    (safe : 64≤r.start) (raw : parse body=.ok pe) (old : validateBytes body=.ok ())
    (free : unowned (ownership body pe.elf) r=true) : validateBytes (patched src (body++tail) r)=.ok () := by
  let h:=pe.elf.header
  have head := headerOf raw
  have rights := readRights safe pe head free
  have bigger : body.size≤(body++tail).size := by simp
  have ranges := Parse.header_ranges head
  have next := Parse.header_growth head bigger (RestoreGrow.prefix_window tail (p:=0) (n:=64) (by omega))
  have tables := RestoreGrow.prefixTables tail head
  have nextRights : Rights (body++tail) h r := by
    obtain ⟨headOK,pb,pf,sb,sf,sections⟩ := rights
    refine ⟨headOK,Nat.le_trans pb bigger,pf,Nat.le_trans sb bigger,sf,?_⟩
    have sh : rows (body++tail) h=rows body h := tables.2
    rw [sh]
    exact sections
  exact preserved placed nextRights next (RestoreGrow.valid_append tail old)
end Restored
