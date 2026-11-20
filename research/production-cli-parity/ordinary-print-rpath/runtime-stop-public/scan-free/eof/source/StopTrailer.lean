import Patchelf.CLI.Flags
import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Research.StopTrailer
open Patchelf.Elf FileTrailer ClassView StoredNeeded
private theorem self_eq (a : ByteArray) : (a == a) = true := by cases a with | mk x => exact beq_self_eq_true x

theorem ownership_of_records {src dst : ByteArray} {before after : ElfFile}
    (header : after.header = before.header) (programs : after.phdrs = before.phdrs)
    (sections : Decode.decodeShdrs dst before.header.shoff.val before.header.shnum.toNat =
      Decode.decodeShdrs src before.header.shoff.val before.header.shnum.toNat) :
    ownership dst after = ownership src before := by simp [ownership,header,programs,sections]

def active (src : ByteArray) (parts : Input) := parts.holes.filter (hasData src)
def window (r : Interval) : Span := ⟨r.start,r.stop-r.start⟩

structure Available (src : ByteArray) (elf : ElfFile) (parts : Input) (ws : Words) : Prop where
  full : parts.body = src
  endFit : (ownership src elf).stop ≤ src.size
  license : Licensed src ws ((active src parts).toList.map window)
  holes : ∀ r ∈ active src parts, r.start ≤ r.stop ∧
    ((ownership src elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop)) = false

private theorem unchanged {m : Type → Type} [Monad m] [LawfulMonad m] {xs : List α} {f : α → β → m (ForInStep β)} {b : β}
    (h : ∀ x ∈ xs, f x b = pure (.yield b)) : forIn xs b f = pure b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [List.forIn_cons,h x (by simp)] using ih (fun y hy => h y (by simp [hy]))

/-- On a changed, fixed-layout body, source-owned holes stay where they were,
and the source suffix is appended exactly once. The old file and the new body
can have different sizes. -/
theorem restore_body {src body dst : ByteArray} {elf : ElfFile} {parts : Input}
    (input : parts.body = body) (prefixSize : body.size ≤ src.size) (changed : (dst == body) = false)
    (pe : ParsedElf) (parsed : parse dst = .ok pe)
    (same : ownership dst pe.elf = ownership src elf)
    (endFit : (ownership src elf).stop ≤ dst.size)
    (holes : ∀ r ∈ active src parts,
      ((ownership src elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop)) = false ∧
        r.stop ≤ dst.size ∧ (src.extract r.start r.stop == dst.extract r.start r.stop) = true) :
    restore src elf parts dst = .ok (dst ++ src.extract body.size src.size) := by
  unfold restore
  simp only [input,changed,Bool.false_eq_true,↓reduceIte,pure_bind]
  split
  · rename_i quick
    have len : body.size = src.size := by simpa using (Bool.and_eq_true_iff.mp quick).2
    simp [len,pure,Except.pure]
  simp only [parsed,Except.mapError,bind,Except.bind,same, Nat.not_lt_of_le endFit,↓reduceIte]
  rw [← Array.forIn_toList (xs := parts.holes.filter (hasData src))]
  rw [unchanged (h := by
    intro r hr
    rcases holes r (Array.mem_toList_iff.mp hr) with ⟨free,fit,eq⟩
    simp [free,fit,eq])]
  simp [ByteArray.copySlice_eq_append,pure,Except.pure,show body.size+(src.size-body.size)=src.size by omega]

/-- Derive every loop observation from the input prefix and the planned byte license. -/
theorem restore_prefix {src : ByteArray} {elf : ElfFile} {parts : Input} {ws : Words}
    (bodyEq : parts.body = src.extract 0 parts.body.size) (len : parts.body.size ≤ src.size)
    (changed : (emit parts.body ws == parts.body) = false)
    (pe : ParsedElf) (parsed : parse (emit parts.body ws) = .ok pe)
    (same : ownership (emit parts.body ws) pe.elf = ownership src elf)
    (endFit : (ownership src elf).stop ≤ parts.body.size)
    (license : Licensed parts.body ws ((active src parts).toList.map window))
    (holes : ∀ r ∈ active src parts, r.start ≤ r.stop ∧
      ((ownership src elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop)) = false) :
    restore src elf parts (emit parts.body ws) =
      .ok (emit parts.body ws ++ src.extract parts.body.size src.size) := by
  apply restore_body rfl len changed pe parsed same (by simpa using endFit)
  intro r hr
  have mem : window r ∈ (active src parts).toList.map window :=
    List.mem_map.mpr ⟨r, by simpa using hr,rfl⟩
  obtain ⟨ord,free⟩ := holes r hr
  have total : r.start + (r.stop-r.start) = r.stop := by omega
  have fit := (license.2 _ mem).1
  have keeps := emit_read license mem
  simp only [window,Span.bytes,total] at fit keeps
  have orig : parts.body.extract r.start r.stop = src.extract r.start r.stop := by
    conv => lhs; rw [bodyEq]
    simp [ByteArray.extract_extract,Nat.min_eq_left fit]
  refine ⟨free, by simpa using fit, ?_⟩
  rw [keeps,orig]
  cases src.extract r.start r.stop with | mk arr => exact beq_self_eq_true arr

theorem restore_fixed {src : ByteArray} {elf : ElfFile} {parts : Input} {ws : Words}
    (source : Available src elf parts ws)
    (pe : ParsedElf) (parsed : parse (emit src ws) = .ok pe)
    (same : ownership (emit src ws) pe.elf = ownership src elf) :
    restore src elf parts (emit src ws) = .ok (emit src ws) := by
  by_cases identity : emit src ws = src
  · simp [restore,source.full,identity,self_eq,pure,Except.pure]
  · have different : (emit src ws == src) = false := by
      cases a : emit src ws with | mk x =>
        cases src with | mk y =>
          change (x == y) = false
          apply beq_eq_false_iff_ne.mpr
          intro eq; exact identity (a.trans (congrArg ByteArray.mk eq))
    obtain ⟨full,ends,lic,holes⟩ := source
    have common : parts.body = src.extract 0 parts.body.size := by simp [full]
    simpa only [full,ByteArray.extract_same,ByteArray.append_empty] using
      (restore_prefix (ws := ws) common (by simp [full]) (by simpa only [full] using different)
        pe (by simpa only [full] using parsed) (by simpa only [full] using same)
        (by simpa only [full] using ends) (by simpa only [full] using lic) holes)
end Patchelf.Research.StopTrailer
#print axioms Patchelf.Research.StopTrailer.restore_fixed
