import Compose
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

def Read.added (r : Read) (i : Nat) : Read := ⟨r.head,r.rows ++ [(29,i)],r.sym,r.names⟩

/-- Only the original file, its source geometry and the registered request are used. -/
structure Reversal (src : ByteArray) (r : Read) (ss : List Span) (i : Nat) : Prop where
  pathless : r.rows.filter DynamicRows.retained = r.rows
  tagFit : let t := r.head.field r.rows.length .tag
           t.pos+t.len ≤ src.size
  oldTag : let t := r.head.field r.rows.length .tag
           t.bytes src = encode r.head.v.format t.len 0
  frames : let t := r.head.field r.rows.length .tag
           ∀ q ∈ (r.added i).stopFrame ss, q ∈ (makePlan src r ss).frame ∨
             (q.pos+q.len ≤ src.size ∧ (q.pos+q.len ≤ t.pos ∨ t.pos+t.len ≤ q.pos))
  prefixCells : ∀ j : Fin r.rows.length, ∀ key ∈ [Slot.tag,.value],
    let s := r.head.field j key
    ∃ q ∈ (r.added i).stopFrame ss, q.pos ≤ s.pos ∧ s.pos+s.len ≤ q.pos+q.len

theorem source_sequence (source : Source v src text r ss i) (reversal : Reversal src r ss i) :
    ∃ middle out, setClassPath src text false none page keepOld = .ok middle ∧
      read middle = .ok (r.added i,ss) ∧ removePreferred middle = .ok out ∧
      read out = .ok (r,ss) ∧ observe out = observe src ∧
      (StringTable.mk (r.head.pool.file.bytes middle)).lookup i = some text ∧
      removePreferred out = .ok out := by
  let p := makePlan src r ss
  let ws := PathIndex.words v.format [(p.site,i)] ++ p.fixed
  let middle := emit src ws
  let added := r.added i
  let f := r.head.v.format
  let t := r.head.field r.rows.length .tag
  let frame := added.stopFrame ss
  have lic : Licensed src ws p.frame := source.allocation.2
  have built : setClassPath src text false none page keepOld = .ok middle :=
    (setClassPath_stored source.viewSource source.preparation source.allocation).1
  obtain ⟨out,eq,reading,denotes⟩ := set_fresh (page := page) (keepOld := keepOld) source
  obtain rfl := Except.ok.inj (eq.symm.trans built)
  have fresh : read middle = .ok (added,ss) := reading
  have filtered : added.rows.filter DynamicRows.retained = r.rows := by
    simp [added,Read.added,List.filter_append,DynamicRows.retained,reversal.pathless]
  have wordEq : added.stopWords middle false = [(t,encode f t.len 0)] := by
    simp only [Read.stopWords,Bool.false_eq_true,if_false,filtered]; rfl
  have restore := restore_licensed lic reversal.tagFit reversal.frames
  rw [reversal.oldTag] at restore
  have cells := active_source (read_parts fresh).2.1
  have oldCell (j : Fin r.rows.length) :
      r.head.row middle j = r.rows[j] := by
    have atMiddle := cells.2 (⟨j.val,by simp [added,Read.added]; omega⟩ : Fin added.rows.length)
    simpa [added,Read.added,List.getElem_append_left j.isLt] using atMiddle
  have encoded : (encode f t.len 0).size = t.len := by
    rw [← reversal.oldTag]
    simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left reversal.tagFit,t]
  have ready : StopReady middle added ss false := by
    refine ⟨by simpa only [wordEq] using restore,?_⟩
    rw [filtered,wordEq]
    apply checked_prefix
    · exact Nat.lt_trans (Nat.lt_succ_self _) source.room
    · intro j; exact cells.1 r.rows[j] (by simp [added,Read.added,List.getElem_mem])
    · intro j
      obtain ⟨q,mem,lo,hi⟩ := reversal.prefixCells j .tag (by simp)
      exact cell?_framed mem lo hi (congrArg Prod.fst (oldCell j))
    · intro j
      obtain ⟨q,mem,lo,hi⟩ := reversal.prefixCells j .value (by simp)
      exact cell?_framed mem lo hi (congrArg Prod.snd (oldCell j))
    · exact cell?_written (by simp [added,Read.added,t]) encoded (index_encode (Nat.pow_pos (by decide)))
  have present : added.rows.all DynamicRows.retained = false := by
    simp [added,Read.added,DynamicRows.retained]
  obtain ⟨plan,remove,observed⟩ := removeStop_useful fresh present (.inr ready)
  rw [filtered] at observed
  have endRead : read plan.output = .ok (r,ss) := observed
  have startRead : read src = .ok (r,ss) := by
    cases r
    simp [read,source.headerSource,source.rowsSource,source.symbolSource,source.namesSource,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ident : plan.source = added := congrArg Prod.fst (Except.ok.inj (plan.reading.symm.trans fresh))
  have keep : r.head.pool.file ∈ plan.source.stopFrame plan.trace := by
    rw [ident]; simp [Read.stopFrame,Read.removalFrame,added,Read.added]
  have pool := (plan.frame keep).trans (emit_read lic (by simp [p,makePlan,Plan.frame]))
  refine ⟨middle,plan.output,built,fresh,by rw [removePreferred_eq,remove]; rfl,endRead,?_,denotes,removePreferred_again plan⟩
  simp [observe,endRead,startRead,pool,Bind.bind,Except.bind,Pure.pure,Except.pure]
end Patchelf.Elf.ClassView.StoredRunpath
