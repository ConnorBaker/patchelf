import Support
import LoopSpec
open Patchelf Elf FileTrailer ClassView RestoreGrow
namespace Restored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem appendCopy (src out : ByteArray) (p n : Nat) :
    src.copySlice p out out.size n=out++src.extract p (p+n) := by simp [ByteArray.copySlice_eq_append]

private theorem bindOK {a : Except String α} {k : α → Except String β} (h : (a >>= k)=.ok y) :
    ∃ x, a=.ok x ∧ k x=.ok y := by cases a with | error => contradiction | ok x => exact ⟨x,rfl,h⟩

private theorem afterLoops (own : FileTrailer.Ownership) (holes : Array Interval) (src raw w : ByteArray)
    (fr : Support raw w own) (safe : ∀ r∈holes,64≤r.start ∧ r.start≤r.stop ∧ r.stop≤src.size) :
    ∀ o, (do
      let mut out := w
      let mut ds := #[]
      for r in holes do
        let free := !own.ranges.any (fun z => r.start<z.stop && z.start<r.stop)
        if free && r.stop≤out.size && src.extract r.start r.stop==out.extract r.start r.stop then continue
        if free && r.stop≤out.size && !hasData out r then out := src.copySlice r.start out r.start (r.stop-r.start)
        else ds := ds.push r
      for r in ds do out := src.copySlice r.start out out.size (r.stop-r.start)
      return src.copySlice src.size out out.size (src.size-src.size) : Except String ByteArray)=.ok o → Support raw o own := by
  intro o together
  obtain ⟨first,walk,rest⟩ := bindOK together
  obtain ⟨last,appended,issued⟩ := bindOK rest
  have one := resultOfLoop holes _ (fun b : MProd (Array Interval) ByteArray => Support raw b.snd own) fr (by
    intro r mem st certified result worked
    obtain ⟨header,ord,lim⟩ := safe r mem
    dsimp only at worked
    split at worked
    · cases worked; exact certified
    · split at worked
      · rename_i yes
        obtain ⟨⟨free,fit⟩,_⟩ := Bool.and_eq_true_iff.mp yes |>.imp_left Bool.and_eq_true_iff.mp
        cases worked
        exact certified.copy ⟨ord,lim,of_decide_eq_true fit⟩ header (by simpa only [Bool.not_eq_true'] using free)
      · cases worked;exact certified) walk
  have two := resultOfLoop first.fst _ (fun b => Support raw b own) one (by
    intro r _ out prior s changeEq
    cases changeEq
    simpa only [appendCopy] using prior.append (src.extract r.start (r.start+(r.stop-r.start)))) appended
  have id : src.copySlice src.size last last.size (src.size-src.size)=last := by simp [ByteArray.copySlice_eq_append]
  change Except.ok _ = Except.ok o at issued
  rw [id] at issued
  cases issued;exact two

theorem restoredSupport (whole : parts.body=src) (different : body≠src) (raw : parse body=.ok pe)
    (safe : ∀ r∈parts.holes.filter (hasData src),64≤r.start ∧ r.start≤r.stop ∧ r.stop≤src.size)
    (success : restore src orig parts body=.ok out) : Support body out (ownership body pe.elf) := by
  have changed : (body==parts.body)=false := by simpa [whole] using different
  unfold restore at success
  simp only [changed,Bool.false_eq_true,if_false] at success
  split at success
  · cases success;exact Support.initial _ _
  · let own := ownership body pe.elf
    simp only [raw,Except.mapError,bind,Except.bind,pure,Except.pure,whole] at success
    have suffix := afterLoops own (parts.holes.filter (hasData src)) src body
    split at success
    · split at success
      · apply suffix _ _ safe _ success
        rw [appendCopy]
        exact (Support.initial _ _).append _
      · contradiction
    · exact suffix _ (Support.initial _ _) safe _ success
end Restored
