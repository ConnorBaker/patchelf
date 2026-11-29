import Named
open Editor Header Dynamic FileReading
open private withPath readPath from Editor.Dynamic
open private equalSize from WheelDirectory
namespace Wheel
/-- NEEDED lookups can fail before the path is returned. Their relative position around the unique RPATH is immaterial. -/
private theorem readForced (pool path : ByteArray) (needed later : List Nat) (i : Nat) (rows : List WordRow)
    (order : pathRows rows = needed.map (1,·) ++ (15,i) :: later.map (1,·))
    (found : ∀ n ∈ needed, ∃ s, StringPool.lookup pool n = .ok s)
    (after : ∀ n ∈ later, ∃ s, StringPool.lookup pool n = .ok s)
    (value : StringPool.lookup pool i = .ok path) : readPath pool rows = .ok path := by
  unfold readPath Dynamic.Named.readPath Dynamic.Named.electPath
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
  let v ← Fit.Named.project src ws
  let rs := v.words
  let large := v.pool
  let suffix := large.extract pool.size large.size
  let ⟨grow⟩ ← verified (large = pool ++ suffix)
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
  return ⟨v.read path seen (fun _ _ p => pure p)⟩
end Wheel
