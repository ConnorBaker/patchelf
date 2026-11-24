import WheelDirectory
open Editor Header Dynamic FileReading
open private withPath withNamedInput readPath queryName require from Editor.Dynamic
open private equalSize from WheelDirectory
namespace Wheel
/-- NEEDED lookups can fail before the path is returned. Their relative position around the unique RPATH is immaterial. -/
private theorem readForced (pool path : ByteArray) (needed later : List Nat) (i : Nat) (rows : List WordRow)
    (order : pathRows rows = needed.map (1,·) ++ (15,i) :: later.map (1,·))
    (found : ∀ n ∈ needed, ∃ s, StringPool.lookup pool n = .ok s)
    (after : ∀ n ∈ later, ∃ s, StringPool.lookup pool n = .ok s)
    (value : StringPool.lookup pool i = .ok path) : readPath pool rows = .ok path := by
  unfold readPath
  rw [order]
  clear order
  induction needed with
  | nil =>
    simp only [List.map_nil,List.nil_append,List.forIn_cons,show ((15:Nat) == 1) = false from rfl,
      show ((15:Nat) == 29) = false from rfl,Bool.false_eq_true,ite_false,Bool.not_false,Bool.or_true,ite_true,
      queryName,value,Except.mapError,bind,Except.bind,pure,Except.pure]
    induction later with
    | nil => rfl
    | cons n ns ih =>
      obtain ⟨s,ok⟩ := after n List.mem_cons_self
      have tail := ih fun n hn => after n (List.mem_cons_of_mem _ hn)
      simpa only [Function.comp_apply,Function.const_apply,Functor.mapConst,Functor.map,Except.map,List.map_cons,
        List.forIn_cons,beq_self_eq_true,ite_true,ok,discard,bind,Except.bind,pure,Except.pure] using tail
  | cons n ns ih =>
    obtain ⟨s,ok⟩ := found n List.mem_cons_self
    have tail := ih fun n hn => found n (List.mem_cons_of_mem _ hn)
    simpa only [Function.comp_apply,Function.const_apply,Functor.mapConst,Functor.map,Except.map,List.map_cons,List.cons_append,List.forIn_cons,beq_self_eq_true,ite_true,queryName,ok,
      Except.mapError,discard,bind,Except.bind,pure,Except.pure] using tail

/-- The final section-named path stays at its original index in the unchanged prefix of
    the elected .dynstr. The dependency rows may elect newly appended spellings. -/
def retainedPath (src : ByteArray) (ws : Writes) (path : ByteArray) :
    Option (PLift (printPath? (emit src ws) = .ok (some path))) := do
  let ⟨(f,original,pool),_⟩ ← acquire (neededInput src)
  let rows ← (queryWords f original).toOption
  let some (_,i) := rows.find? (fun r => r.1 == 15) | none
  let ⟨old⟩ ← verified ((StringPool.lookup pool i).toOption = some path)
  let out := emit src ws
  let head : Area := ⟨0,64⟩
  let ⟨bounded,room,fixed⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [head] ws = true)
  have size := equalSize src ws bounded
  have hdr : out.extract 0 64 = head.bytes src := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨sh,hs⟩ ← projectedTable src ws (head.bytes src) false size
  let ⟨names,hn⟩ ← acquire (Section.stringTable (head.bytes src) sh.2)
  let ⟨bn⟩ ← verified (names.file.stop ≤ src.size)
  let scope := (sh.2,Fit.projected src ws names.file)
  have tableAt : table out (head.bytes src) false = .ok sh := hs
  have scopeAt : namedScope out = .ok scope := by
    simp only [namedScope,Section.rows,hdr,ok,tableAt,hn,bind,Except.bind,pure,Except.pure]
    rw [show names.file.bytes out = _ from Fit.window src ws names.file bn]
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let large := Fit.projected src ws str.file
  let suffix := large.extract pool.size large.size
  let ⟨data,db,sb,grow,endByte⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ src.size ∧ str.file.stop ≤ src.size ∧
    large = pool ++ suffix ∧ large[large.size-1]? = some 0)
  let fmt := format (head.bytes src)
  have formatAt : format out = fmt := by
    have byte (j : Nat) (small : j < 64) : (out.extract 0 64)[j]? = out[j]? := by
      by_cases h : j < out.size
      · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
      · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
    simp only [fmt,← hdr,format,byte 4 (by decide),byte 5 (by decide)]
  let ⟨aligned⟩ ← verified (dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (Fit.projected src ws dyn.file))
  let (leading,suffixRows) := (pathRows rs).span (fun r => r.1 == 1)
  let before := leading.map Prod.snd
  let after := suffixRows.drop 1 |>.map Prod.snd
  let ⟨order,valid⟩ ← verified (pathRows rs = before.map (1,·) ++ (15,i) :: after.map (1,·) ∧
    ∀ n ∈ before ++ after, (StringPool.lookup large n).toOption.isSome = true)
  have found (n : Nat) (h : n ∈ before ++ after) : ∃ s, StringPool.lookup large n = .ok s := by
    cases e : StringPool.lookup large n with
    | ok s => exact ⟨s,rfl⟩
    | error err => have hv := valid n h; simp [e,Except.toOption] at hv
  have seen := readForced large path before after i rs order (fun n h => found n (List.mem_append_left _ h))
    (fun n h => found n (List.mem_append_right _ h)) (grow ▸ StringPool.retained pool suffix (okOfSome old))
  have dp : dyn.file.bytes out = Fit.projected src ws dyn.file := Fit.window src ws dyn.file db
  have sp : str.file.bytes out = large := Fit.window src ws str.file sb
  have db' : dyn.file.stop ≤ out.size := size ▸ db
  have sb' : str.file.stop ≤ out.size := size ▸ sb
  return ⟨by
    change printPath? out = _
    simp [printPath?,withPath,withNamedInput,scopeAt,hd,data,ht,sp,endByte,db',sb',formatAt,aligned,
      dp,hrows,seen,require,bind,Except.bind,pure,Except.pure]⟩
end Wheel
