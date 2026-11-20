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

theorem restore_fixed {src : ByteArray} {elf : ElfFile} {parts : Input} {ws : Words}
    (source : Available src elf parts ws)
    (pe : ParsedElf) (parsed : parse (emit src ws) = .ok pe)
    (same : ownership (emit src ws) pe.elf = ownership src elf) :
    restore src elf parts (emit src ws) = .ok (emit src ws) := by
  have self := self_eq src
  have frame (r : Interval) (hr : r ∈ active src parts) :
      r.stop ≤ (emit src ws).size ∧ (src.extract r.start r.stop == (emit src ws).extract r.start r.stop) = true := by
    have mem : window r ∈ (active src parts).toList.map window := List.mem_map.mpr ⟨r, by simpa using hr,rfl⟩
    have h := emit_read source.license mem
    have ord := (source.holes r hr).1
    have eq : r.start+(r.stop-r.start) = r.stop := by omega
    have fit := (source.license.2 _ mem).1
    simp only [window,Span.bytes,eq] at fit h
    exact ⟨by simpa using fit,by rw [h]; apply self_eq⟩
  unfold restore
  by_cases identity : emit src ws = src
  · simp [source.full,identity,self,pure,Except.pure]
  have different : ((emit src ws) == src) = false := by
    cases a : emit src ws with | mk x =>
      cases src with | mk y =>
        change (x == y) = false
        apply beq_eq_false_iff_ne.mpr
        intro eq; exact identity (a.trans (congrArg ByteArray.mk eq))
  simp only [source.full,different,Bool.false_eq_true,↓reduceIte]
  have bounded : ¬ (ownership src elf).stop > (emit src ws).size := by simpa using source.endFit
  simp only [beq_self_eq_true, Bool.and_true, pure_bind, parsed, Except.mapError]
  split
  · rfl
  simp only [bind, Except.bind, same, bounded, ↓reduceIte]
  rw [← Array.forIn_toList (xs := parts.holes.filter (hasData src))]
  rw [unchanged (h := by
    intro r hr
    have mem : r ∈ active src parts := Array.mem_toList_iff.mp hr
    rcases frame r mem with ⟨fit, eq⟩
    have bound : r.stop ≤ src.size := by simpa using fit
    simp [bound,eq,(source.holes r mem).2])]
  simp [ByteArray.copySlice_eq_append,pure,Except.pure]
  simpa only [emit_size] using ByteArray.extract_zero_size (b := emit src ws)
end Patchelf.Research.StopTrailer
