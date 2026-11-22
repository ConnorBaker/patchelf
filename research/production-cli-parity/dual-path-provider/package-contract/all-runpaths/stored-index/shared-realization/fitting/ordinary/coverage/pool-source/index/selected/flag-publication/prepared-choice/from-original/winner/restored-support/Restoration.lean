import RetainedGrowth
open Patchelf Elf FileTrailer ClassView
namespace Restored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private structure OneSource (src : ByteArray) (r : Interval) : Prop where
  header : 64≤r.start
  order : r.start≤r.stop
  limit : r.stop≤src.size

private def finish (src w : ByteArray) (r : Interval) (free : Bool) : ByteArray :=
  if free && r.stop≤w.size && src.extract r.start r.stop==w.extract r.start r.stop then w
  else if free && r.stop≤w.size && !hasData w r then patched src w r
  else w ++ src.extract r.start (r.start+(r.stop-r.start))

private theorem finishedValid (one : OneSource src r) (raw : parse body=.ok pe) (old : validateBytes body=.ok ())
    (tail : ByteArray) :
    validateBytes (finish src (body++tail) r (unowned (ownership body pe.elf) r))=.ok () := by
  let w := body++tail
  have prior := RestoreGrow.valid_append tail old
  unfold finish
  split
  · exact prior
  · split
    · rename_i patch
      obtain ⟨⟨free,fit⟩,_⟩ := Bool.and_eq_true_iff.mp patch |>.imp_left Bool.and_eq_true_iff.mp
      simp only [decide_eq_true_eq] at fit
      apply patchedGrowth pe tail ⟨one.order,one.limit,fit⟩ one.header raw old free
    · exact RestoreGrow.valid_append _ prior

private theorem inner (src w : ByteArray) (r : Interval) (free : Interval → Bool) :
    (do
      let mut out := w
      let mut ds := #[]
      for s in #[r] do
        if free s && s.stop≤out.size && src.extract s.start s.stop==out.extract s.start s.stop then continue
        if free s && s.stop≤out.size && !hasData out s then out := src.copySlice s.start out s.start (s.stop-s.start)
        else ds := ds.push s
      for s in ds do out := src.copySlice s.start out out.size (s.stop-s.start)
      pure (src.copySlice src.size out out.size (src.size-src.size)) : Except String ByteArray)=.ok (finish src w r (free r)) := by
  have endCopy (v : ByteArray) : src.copySlice src.size v v.size (src.size-src.size)=v := by
    simp [ByteArray.copySlice_eq_append]
  simp only [endCopy]
  by_cases fr : free r=true <;> by_cases fit : r.stop≤w.size <;>
    by_cases same : src.extract r.start r.stop=w.extract r.start r.stop <;>
    by_cases zero : hasData w r=false <;>
    simp [fr,fit,same,zero,finish,appendCopy,patched,bind,Except.bind,pure,Except.pure]

theorem restored (whole : parts.body=src) (different : body≠src) (raw : parse body=.ok pe)
    (old : validateBytes body=.ok ()) (one : parts.holes.filter (hasData src)=#[r])
    (header : 64≤r.start) (order : r.start≤r.stop) (limit : r.stop≤src.size)
    (success : restore src orig parts body=.ok out) : validateBytes out=.ok () := by
  have changed : (body==parts.body)=false := by simpa [whole] using different
  unfold restore at success
  simp only [changed,Bool.false_eq_true,if_false,one] at success
  have empty : (#[r] : Array Interval).isEmpty=false := rfl
  simp only [empty,Bool.false_and, Bool.false_eq_true,if_false,raw,Except.mapError,bind,Except.bind,pure,Except.pure,whole] at success
  let own := ownership body pe.elf
  have equ (w : ByteArray) := inner src w r (unowned own)
  dsimp only [bind,Except.bind,pure,Except.pure,unowned,own] at equ
  split at success
  · split at success
    · have esc := (equ (src.copySlice body.size body body.size (own.stop-body.size))).symm.trans success
      injection esc with eq
      rw [← eq,appendCopy]
      exact finishedValid ⟨header,order,limit⟩ raw old _
    · contradiction
  · have esc := (equ body).symm.trans success
    injection esc with eq
    rw [← eq]
    simpa using finishedValid ⟨header,order,limit⟩ raw old ByteArray.empty
end Restored
