import OriginalMeaning
import StoredPathRole
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
deriving instance ReflBEq for Span
deriving instance LawfulBEq for Span

def rowSpan (r : Read) (n : Nat) : Span :=
  ⟨r.head.dyn.file.pos+n*r.head.v.format.dynamic.size,r.head.v.format.dynamic.size⟩

private def FullCopy (src : ByteArray) (ws : Words) (r : Read) (ss : List Span) (i : Nat) : Prop :=
  let slot := rowSpan r r.rows.length
  let next := rowSpan r (r.rows.length+1)
  let front : Span := ⟨0,slot.pos⟩
  let tail : Span := ⟨slot.pos+slot.len,src.size-(slot.pos+slot.len)⟩
  let tag := r.head.field r.rows.length .tag
  slot.pos+slot.len ≤ src.size ∧ next.bytes src = slot.bytes src ∧
    Licensed src ws [front,tail,next] ∧
    (((r.added i).stopFrame ss).all fun q => decide (q ∈ (makePlan src r ss).frame ∨
      (q.pos+q.len ≤ src.size ∧ (q.pos+q.len ≤ slot.pos ∨ slot.pos+slot.len ≤ q.pos)))) = true ∧
    slot.pos ≤ tag.pos ∧ tag.pos+tag.len ≤ slot.pos+slot.len ∧
    index r.head.v.format ((slot.bytes src).extract (tag.pos-slot.pos) (tag.pos-slot.pos+tag.len)) = 0

instance : Decidable (FullCopy src ws r ss i) := by dsimp only [FullCopy]; infer_instance

private theorem undo_slot (s : Span) (fit : s.pos+s.len ≤ src.size)
    (lic : Licensed src ws [Span.mk 0 s.pos,⟨s.pos+s.len,src.size-(s.pos+s.len)⟩,next]) :
    emit (emit src ws) [(s,s.bytes src)] = src := by
  have pre := emit_read lic (s:=⟨0,s.pos⟩) (by simp)
  have post := emit_read lic (s:=⟨s.pos+s.len,src.size-(s.pos+s.len)⟩) (by simp)
  have endEq : s.pos+s.len+(src.size-(s.pos+s.len))=src.size := by omega
  simp only [Span.bytes,Nat.zero_add,endEq] at pre post
  have sz : (s.bytes src).size = s.len := by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit]
  have low : s.len ≤ src.size-s.pos := by omega
  change oneCopy (emit src ws) s.pos (s.bytes src) = src
  rw [oneCopy,ByteArray.copySlice_eq_append]
  simp only [emit_size,sz,Nat.min_eq_left low,Nat.zero_add]
  simp only [ByteArray.size_data,sz,Nat.sub_zero,Nat.min_self,emit_size,pre,post]
  have full : (s.bytes src).extract 0 s.len = s.bytes src := by rw [← sz,ByteArray.extract_zero_size]
  rw [full]
  unfold Span.bytes
  rw [← ByteArray.extract_eq_extract_append_extract s.pos (by omega) (by omega),
      ← ByteArray.extract_eq_extract_append_extract (s.pos+s.len) (by omega) fit,ByteArray.extract_zero_size]

private theorem enclosed_zero (outer : Span) (bytes : ByteArray) (tag : Span)
    (lo : outer.pos ≤ tag.pos) (hi : tag.pos+tag.len ≤ outer.pos+outer.len)
    (zero : index f (bytes.extract (tag.pos-outer.pos) (tag.pos-outer.pos+tag.len)) = 0) :
    (cell? src f [(outer,bytes)] frame tag 0).isSome := by
  unfold cell?
  rw [Option.orElse_eq_or,Option.isSome_or]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.findSome?_isSome_iff.mpr
  exact ⟨⟨(outer,bytes),by simp⟩,by simp,by simp [lo,hi,zero]⟩

def putWords (v : View) (src : ByteArray) (r : Read) (ss : List Span) (i : Nat) :=
  let p := makePlan src r ss
  PathIndex.words v.format [(p.site,i)] ++ p.fixed

private theorem chooses (reading : read mid = .ok (a,ss))
    (present : a.rows.all DynamicRows.retained = false)
    (ready : StopReady mid a ss c)
    (priority : c = true ∨ ¬ Licensed mid (a.stopWords mid true) (a.stopFrame ss))
    (restored : emit mid (a.stopWords mid c) = src) :
    removePreferred mid = .ok src := by
  obtain ⟨plan,checked⟩ := checkStop_useful reading ready
  have spec : plan.source = a ∧ plan.copyResidual = c := by
    simp only [checkStop,Bind.bind,Except.bind,Pure.pure,Except.pure] at checked
    split at checked <;> cases checked
    exact ⟨rfl,rfl⟩
  have out : plan.output = src := by simpa only [StopPlan.output,spec.1,spec.2] using restored
  have selected : chooseStop mid ⟨(a,ss),reading⟩ = .ok plan := by
    rcases priority with rfl|no
    · simp only [chooseStop,checked]; rfl
    · cases c
      · have reject : checkStop mid a ss reading true = .error "terminator choice conflicts with an elected source read" := by
          simp only [checkStop,checkRemoved,dif_neg no,bind,Except.bind]
        simp only [chooseStop,reject]
        exact checked
      · simp only [chooseStop,checked]; rfl
  simp [removePreferred,marked_success reading,stopAt,present,selected,bind,Except.bind,Functor.map,Except.map]
  exact congrArg Except.ok out

private theorem prefix_ready (source : Source v src text r ss i)
    (reading : read mid = .ok (r.added i,ss))
    (stop : (cell? mid r.head.v.format ws ((r.added i).stopFrame ss) (r.head.field r.rows.length .tag) 0).isSome) :
    (prefix? mid ws ((r.added i).stopFrame ss) r.head r.rows).isSome := by
  let a := r.added i
  have cells := active_source (read_parts reading).2.1
  have oldCell (j : Fin r.rows.length) : r.head.row mid j = r.rows[j] := by
    have m := cells.2 (⟨j.val,by simp [a,Read.added]; omega⟩ : Fin a.rows.length)
    simpa [a,Read.added,List.getElem_append_left j.isLt] using m
  apply checked_prefix
  · exact Nat.lt_trans (Nat.lt_succ_self _) source.room
  · intro j; exact cells.1 r.rows[j] (by simp [Read.added,List.getElem_mem])
  · intro j
    obtain ⟨q,mem,x,y⟩ := prefix_geometry r ss i (source_pathless source) j .tag (by simp)
    exact cell?_framed mem x y (congrArg Prod.fst (oldCell j))
  · intro j
    obtain ⟨q,mem,x,y⟩ := prefix_geometry r ss i (source_pathless source) j .value (by simp)
    exact cell?_framed mem x y (congrArg Prod.snd (oldCell j))
  · exact stop

private theorem copy_inverse_full (source : Source v src text r ss i)
    (room : FullCopy src (putWords v src r ss i) r ss i) :
    removePreferred (emit src (putWords v src r ss i)) = .ok src := by
  let ws := putWords v src r ss i
  let middle := emit src ws
  let a := r.added i
  let slot := rowSpan r r.rows.length
  let next := rowSpan r (r.rows.length+1)
  let p := makePlan src r ss
  obtain ⟨fit,equal,licensed,frames,lo,hi,zero⟩ := room
  have lic : Licensed src ws p.frame := source.allocation.2
  have built : setClassPath src text false none 4096 false = .ok middle :=
    (setClassPath_stored source.viewSource source.preparation source.allocation).1
  obtain ⟨_,set,fresh,_⟩ := set_fresh (page:=4096) (keepOld:=false) source
  cases Except.ok.inj (set.symm.trans built)
  have reading : read middle = .ok (a,ss) := fresh
  have kept : a.rows.filter DynamicRows.retained = r.rows := by
    simp [a,Read.added,List.filter_append,DynamicRows.retained,source_pathless source]
  have last : next.bytes middle = slot.bytes src := (emit_read licensed (s:=next) (by simp [next])).trans equal
  have words : a.stopWords middle true = [(slot,slot.bytes src)] := by
    simp only [Read.stopWords,if_true,kept]
    have len : a.rows.length = r.rows.length+1 := by simp [a,Read.added]
    rw [len]
    change [(slot,next.bytes middle)] = _
    rw [last]
  have ready : StopReady middle a ss true := by
    refine ⟨words ▸ restore_licensed lic fit (fun q mem => of_decide_eq_true (List.all_eq_true.mp frames q mem)),?_⟩
    rw [kept,words]
    exact prefix_ready source reading (enclosed_zero slot (slot.bytes src) _ lo hi zero)
  apply chooses reading (by simp [a,Read.added,DynamicRows.retained]) ready (.inl rfl)
  rw [words]
  exact undo_slot slot fit licensed

private def TagClear (src : ByteArray) (ws : Words) (r : Read) (ss : List Span) (i : Nat) : Prop :=
  let t := r.head.field r.rows.length .tag
  let n := rowSpan r (r.rows.length+1)
  let frame := (r.added i).stopFrame ss
  Licensed src ws [⟨0,t.pos⟩, ⟨t.pos+t.len,src.size-(t.pos+t.len)⟩,n] ∧
  Licensed src ws frame ∧ ¬ Licensed src [(rowSpan r r.rows.length,n.bytes src)] frame

def CopyRoom (src : ByteArray) (ws : Words) (r : Read) (ss : List Span) (i : Nat) :=
  FullCopy src ws r ss i ∨ TagClear src ws r ss i
instance : Decidable (CopyRoom src ws r ss i) := by unfold CopyRoom TagClear; infer_instance

private theorem licensed_back (h : Licensed src ws frame) (k : Licensed (emit src ws) edits frame) :
    Licensed src edits frame := by
  refine ⟨by simpa only [emit_size] using k.1,?_⟩
  intro q mem
  refine ⟨(h.2 q mem).1,?_⟩
  intro w wm j lo hi
  have eq := congrArg (fun b : ByteArray => b[w.1.pos+j-q.pos]?) (emit_read h mem)
  simp only [Span.bytes] at eq
  rw [DormantFrame.extract_at _ _ _ _ (by omega),DormantFrame.extract_at _ _ _ _ (by omega)] at eq
  have pos : q.pos+(w.1.pos+j-q.pos) = w.1.pos+j := by omega
  rw [pos] at eq
  exact eq.symm.trans ((k.2 q mem).2 w wm j lo hi)

theorem copy_inverse (source : Source v src text r ss i)
    (room : CopyRoom src (putWords v src r ss i) r ss i) :
    removePreferred (emit src (putWords v src r ss i)) = .ok src := by
  rcases room with full|⟨outside,frame,conflict⟩
  · exact copy_inverse_full source full
  let ws := putWords v src r ss i
  let middle := emit src ws
  let a := r.added i
  let t := r.head.field r.rows.length .tag
  let next := rowSpan r (r.rows.length+1)
  obtain ⟨fit,old⟩ := source_tag source
  have built : setClassPath src text false none 4096 false = .ok middle :=
    (setClassPath_stored source.viewSource source.preparation source.allocation).1
  obtain ⟨_,set,fresh,_⟩ := set_fresh (page:=4096) (keepOld:=false) source
  cases Except.ok.inj (set.symm.trans built)
  have reading : read middle = .ok (a,ss) := fresh
  have kept : a.rows.filter DynamicRows.retained = r.rows := by
    simp [a,Read.added,List.filter_append,DynamicRows.retained,source_pathless source]
  have wc : a.stopWords middle false = [(t,t.bytes src)] := by
    simp only [Read.stopWords,Bool.false_eq_true,if_false,kept,old,t]
    rfl
  have ready : StopReady middle a ss false := by
    refine ⟨wc ▸ restore_licensed frame fit (fun q mem => Or.inl mem),?_⟩
    rw [kept,wc]
    apply prefix_ready source reading
    apply cell?_written (bytes := t.bytes src) (by simp [t])
    · simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit,t]
    · change index r.head.v.format ((r.head.field r.rows.length .tag).bytes src) = 0
      rw [old]
      exact index_encode (Nat.pow_pos (by decide))
  apply chooses reading (by simp [a,Read.added,DynamicRows.retained]) ready (.inr ?_)
  · rw [wc]
    exact undo_slot t fit outside
  · intro yes
    have len : a.rows.length = r.rows.length+1 := by simp [a,Read.added]
    have same := emit_read outside (s:=next) (by simp [next])
    simp only [Read.stopWords,if_true,kept,len] at yes
    change Licensed middle [(rowSpan r r.rows.length,next.bytes middle)] (a.stopFrame ss) at yes
    rw [same] at yes
    exact conflict (licensed_back frame yes)
#print axioms copy_inverse
end Patchelf.Elf.ClassView.StoredRunpath
