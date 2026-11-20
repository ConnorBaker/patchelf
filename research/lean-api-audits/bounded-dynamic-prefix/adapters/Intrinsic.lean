import Sequence
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem active_terminator (seen : active row pos fuel = .ok xs) : (row (pos+xs.length)).1 = 0 := by
  simp only [active] at seen
  split at seen <;> rename_i bound
  · simp only [Except.ok.injEq] at seen
    subst xs
    rw [← Array.length_toList,dynamicPrefix_toList,List.takeWhile_eq_take_findIdx_not] at bound
    rw [dynamicPrefix_toList,List.takeWhile_eq_take_findIdx_not]
    let ys := (List.range fuel).map (fun j => row (pos+j))
    let idx := ys.findIdx fun r => r.1 == 0
    change (ys.take _).length < fuel at bound
    simp only [bne,Bool.not_not,List.length_take] at bound ⊢
    have cap : idx ≤ ys.length := List.findIdx_le_length
    change min idx ys.length < fuel at bound
    change (row (pos+min idx ys.length)).1 = 0
    rw [Nat.min_eq_left cap] at bound ⊢
    have room : idx < ys.length := by simpa [ys] using bound
    have hit := List.findIdx_getElem (p := fun r : Nat × Nat => r.1 == 0) (w := room)
    simpa [idx,ys] using hit
  · contradiction

theorem unword_zero (xs : List UInt8) (zero : unword xs = 0) :
    xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [unword] at zero
    have bzero : b.toNat = 0 := by omega
    have tail := ih (by omega)
    have hb : b = 0 := UInt8.toNat_inj.mp bzero
    simpa [List.replicate_succ,hb] using congrArg (List.cons b) tail

theorem word_zero (width : Nat) : word width 0 = List.replicate width 0 := by
  induction width with
  | zero => rfl
  | succ n ih => simp [word,ih,List.replicate_succ]

theorem zero_encoding (zero : index f bytes = 0) : bytes = encode f bytes.size 0 := by
  have digitsZero := unword_zero _ zero
  cases bytes with | mk data =>
    cases h : f.msb <;>
      simp [digits,h] at digitsZero <;>
      simp [encode,word_zero,digits,h,ByteArray.size] <;>
      try exact congrArg List.toArray digitsZero
    all_goals
      have reverted := congrArg List.reverse digitsZero
      simpa using congrArg List.toArray reverted

theorem source_tag (s : Source v src text r ss i) :
    let t := r.head.field r.rows.length .tag
    t.pos+t.len ≤ src.size ∧ t.bytes src = encode r.head.v.format t.len 0 := by
  let t := r.head.field r.rows.length .tag
  let p := makePlan src r ss
  have mem : (t,encode r.head.v.format t.len 29) ∈
      PathIndex.words v.format [(p.site,i)] ++ p.fixed := by simp [p,t,makePlan]
  have fit := (s.allocation.2.1 _ mem).1
  have zero := active_terminator s.rowsSource
  have inv := zero_encoding (show index r.head.v.format (t.bytes src) = 0 by simpa [Header.row,scalarAt,t] using zero)
  have len : (t.bytes src).size = t.len := by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit]
  exact ⟨fit,len ▸ inv⟩

theorem source_pathless (s : Source v src text r ss i) : r.rows.filter DynamicRows.retained = r.rows := by
  have readSource : read src = .ok (r,ss) := by
    simp [read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,Bind.bind,Except.bind,Pure.pure,Except.pure]
  by_cases test : (v.format == r.head.v.format && !text.isEmpty && !text.data.contains 0 &&
    !r.rows.any (fun (t,_) => t == 15 || t == 29)) = true
  · simp at test
    apply List.filter_eq_self.mpr
    intro ⟨tag,value⟩ mem
    simpa [DynamicRows.retained] using test.2 tag value mem
  · have impossible := s.preparation
    simp only [prepare,readSource,need,Bind.bind,Except.bind,if_neg test,reduceCtorEq] at impossible

theorem prefix_geometry (r : Read) (ss : List Span) (i : Nat) (allRows : r.rows.filter DynamicRows.retained = r.rows)
    (j : Fin r.rows.length) (key : Slot) (member : key ∈ [.tag,.value]) :
    let field := r.head.field j key
    ∃ q ∈ (r.added i).stopFrame ss, q.pos ≤ field.pos ∧ field.pos+field.len ≤ q.pos+q.len := by
  let keep : Span := ⟨r.head.dyn.file.pos,r.rows.length*r.head.v.format.dynamic.size⟩
  have filtered : (r.added i).rows.filter DynamicRows.retained = r.rows := by
    simp [Read.added,List.filter_append,DynamicRows.retained,allRows]
  refine ⟨keep,by simp only [Read.stopFrame,filtered]; simp [keep,Read.added],?_⟩
  have tt : (Slot.tag == Slot.tag) = true := rfl
  have tv : (Slot.tag == Slot.value) = false := rfl
  have vv : (Slot.value == Slot.value) = true := rfl
  have lt := j.isLt
  simp at member
  rcases member with rfl|rfl <;> cases wide : r.head.v.format.wide <;>
    simp [Header.field,Format.dynamic,Schema.size,Schema.locate,Format.word,wide,keep,tt,tv,vv] <;> omega

theorem different_request (s : Source v src text r ss i) (distinct : text ≠ other) :
    ¬ Source v src other r ss i :=
  fun rival => distinct (Option.some.inj (s.denotes.symm.trans rival.denotes))

end Patchelf.Elf.ClassView.StoredRunpath
