import OwnedRanges
open Patchelf Patchelf.Elf Patchelf.Elf.FileTrailer ClassView StoredNeeded Reader
namespace Patchelf.Elf.ResolutionCache.Phases
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def restoreOriginal (src : ByteArray) (pe : ParsedElf) (ws : Words) (target : ParsedElf)
    (parsed : parse (emit (split src pe.elf).body ws) = .ok target) :
    Option (PLift (restore src pe.elf (split src pe.elf) (emit (split src pe.elf).body ws) = .ok (emit src ws))) := do
  let input := split src pe.elf
  let body := input.body
  let n := body.size
  let h := target.elf.header
  let cs := sectionImage body ws h
  let own := rangesAt h target.elf.phdrs cs
  let holes := input.holes.filter (hasData src)
  if base : n < src.size ∧ body=src.extract 0 n ∧ Licensed body ws [] ∧
      h.shoff.val+h.shnum.toNat*64 ≤ n ∧ readByte body ws 56 ≠ readU8 body 56 then
    if frames : own.stop ≤ n ∧ ∀ r ∈ holes, own.ranges.any (fun s => r.start < s.stop && s.start < r.stop)=false ∧
        r.start ≤ r.stop ∧ Licensed body ws [⟨r.start,r.stop-r.start⟩] then
      have fit : Fits ws n := fun w h => ⟨(base.2.2.1.1 w h).2.1 ▸ (base.2.2.1.1 w h).1,(base.2.2.1.1 w h).2.1⟩
      have diff : emit body ws ≠ body := fun eq =>
        base.2.2.2.2 ((read_byte body ws fit 56).symm.trans (congrArg (fun b => readU8 b 56) eq))
      have ownEq : ownership (emit body ws) target.elf = own := by
        rw [ranges_elected,sections base.2.2.1 h base.2.2.2.1]
      have hold : ∀ r ∈ holes, (ownership (emit body ws) target.elf).ranges.any
          (fun s => r.start < s.stop && s.start < r.stop)=false ∧ r.stop ≤ (emit body ws).size ∧
          src.extract r.start r.stop = (emit body ws).extract r.start r.stop := by
        intro r mem
        obtain ⟨free,ordered,lic⟩ := frames.2 r mem
        have endEq : r.start+(r.stop-r.start)=r.stop := Nat.add_sub_of_le ordered
        have bound := (lic.2 ⟨r.start,r.stop-r.start⟩ (by simp)).1
        have old := slice_prefix (pos:=r.start) (len:=r.stop-r.start) src body n base.2.1 bound
        have kept := emit_read lic (s:=⟨r.start,r.stop-r.start⟩) (by simp)
        rw [ownEq]
        refine ⟨free,by simpa only [emit_size,endEq] using bound,?_⟩
        simpa only [Span.bytes,endEq] using old.trans kept.symm
      have tail := Research.CacheTrailer.restore_tail diff base.1 parsed
        (by simpa only [ownEq,emit_size] using frames.1) hold
      return ⟨by
        have done := restore_emit src ws n (Nat.le_of_lt base.1) fit
        rw [← base.2.1] at done
        exact tail.trans (congrArg Except.ok done)⟩
    none
  else none
end Patchelf.Elf.ResolutionCache.Phases
