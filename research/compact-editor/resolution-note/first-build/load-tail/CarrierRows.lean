import Editor.ResolutionView
import Init.Data.List.Monadic

open Editor Editor.Header Editor.ResolutionNote
namespace CacheRows

def row (src : ByteArray) (ps : Array Entry) (p : Entry) : E (List ByteArray) := do
  if p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0) then return []
  let words := (← mappedNotes src ps p).map fun b => (scan (format src) b p.alignment).1
  let some first := words.head? | throw "no compatible note page size"
  unless words.all (· == first) do throw "ambiguous mapped resolution note"
  return first

def rows (read : α → E (List β)) (xs : List α) : E (List β) :=
  List.flatten <$> xs.mapM read

theorem rows_append (read : α → E (List β)) (xs ys : List α) :
    rows read (xs ++ ys) = (do return (← rows read xs) ++ (← rows read ys)) := by
  simp only [rows,List.mapM_append]
  cases xs.mapM read <;> cases ys.mapM read <;> simp [List.flatten_append,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private theorem okBind {a : α} {k : α → E β} : (Except.ok a >>= k) = k a := rfl

private theorem accumulate (read : α → E (List β)) (xs : List α) (acc : List β) :
    forIn xs acc (fun p pre => do return .yield (pre ++ (← read p))) =
      (acc ++ ·) <$> rows read xs := by
  induction xs generalizing acc with
  | nil => simp [rows]
  | cons p ps ih =>
    rw [List.forIn_cons]
    cases h : read p with
    | error e => simp [h,rows,bind,Except.bind,Functor.map,Except.map]
    | ok vals =>
      simp only [okBind]
      change forIn (m := E) ps (acc ++ vals) _ = _
      rw [ih]
      simp only [rows,List.mapM_cons,h]
      cases ps.mapM read <;> simp [bind,Except.bind,pure,Except.pure,Functor.map,Except.map,List.append_assoc]

def denotation (src : ByteArray) : E Views := do
  let named := (← Section.named? src sectionName).map fun s => (scan (format src) (s.file.bytes src) 4 true).1.head?
  let (_,ps) ← Section.rows src true
  let runtime ← rows (row src ps) ps.toList
  if runtime.head?.any (!validDescriptor ·) then throw "a resolution cache note is already present with an invalid descriptor"
  return ⟨named,runtime⟩

theorem inspect_eq (src : ByteArray) : inspect src = denotation src := by
  unfold inspect denotation
  cases h : Section.named? src sectionName with
  | error => rfl
  | ok named =>
    cases t : Section.rows src true with
    | error => rfl
    | ok pair =>
      obtain ⟨_,ps⟩ := pair
      simp only [okBind]
      rw [← Array.forIn_toList]
      apply congrArg (fun action : E (List ByteArray) => action >>= _)
      refine Eq.trans (b := forIn (m := E) ps.toList [] (fun p pre => do return .yield (pre ++ (← row src ps p)))) ?_ ?_
      · congr 1
        funext p pre
        unfold row
        split
        · simp only [pure_bind,List.append_nil]
        · cases mappedNotes src ps p with
          | error => rfl
          | ok buffers =>
            simp only [okBind]
            cases (buffers.map fun b => (scan (format src) b p.alignment).1).head? with
            | none => rfl
            | some first => dsimp only; split <;> rfl
      · simpa using accumulate (row src ps) ps.toList []

/-- A genuine earlier or later PT_NOTE may contribute no cache entries. -/
theorem singleRead {src : ByteArray} {pt : Area} {ps : Array Entry} {site active : Entry}
    {pre post : List Entry} {desc : ByteArray}
    (named : Section.named? src sectionName = .ok (some site))
    (namedRead : (scan (format src) (site.file.bytes src) 4 true).1.head? = some desc)
    (programs : Section.rows src true = .ok (pt,ps)) (order : ps.toList = pre ++ [active] ++ post)
    (left : rows (row src ps) pre = .ok []) (contributes : row src ps active = .ok [desc])
    (right : rows (row src ps) post = .ok []) (valid : validDescriptor desc = true) :
    inspect src = .ok ⟨some (some desc),[desc]⟩ := by
  have one : rows (row src ps) [active] = .ok [desc] := by simp [rows,contributes,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
  have inventory : rows (row src ps) ps.toList = .ok [desc] := by
    rw [order,rows_append,rows_append,left,one,right]; rfl
  rw [inspect_eq]
  simp [denotation,named,namedRead,programs,inventory,valid,bind,Except.bind,pure,Except.pure]

theorem emptyRows (read : α → E (List β)) (xs : List α) (neutral : ∀ p ∈ xs, read p = .ok []) :
    rows read xs = .ok [] := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change rows read ([p] ++ ps) = _
    rw [rows_append, ih (fun x h => neutral x (by simp [h]))]
    simp [rows,neutral p (by simp),bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

/-- Page mappings can disagree on other bytes and still deliver the same cache records. -/
theorem fromMapped {src : ByteArray} {ps : Array Entry} {p : Entry} {seen : List ByteArray}
    {first : ByteArray} {later : List ByteArray}
    (enabled : (p.kind != 4 || p.extent == 0 || !covered ps p ||
      (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0)) = false)
    (mapped : mappedNotes src ps p = .ok (first :: later))
    (records : ∀ b ∈ first :: later, (scan (format src) b p.alignment).1 = seen) :
    row src ps p = .ok seen := by
  have same := List.map_eq_replicate_iff.mpr records
  unfold row
  simp only [enabled,Bool.false_eq_true,↓reduceIte,mapped,okBind,same]
  simp [List.head?_replicate,List.all_replicate,pure,Except.pure]

/-- The original six-row client's trailing-carrier theorem follows as a special case. -/
theorem priorSingleRead {out desc record : ByteArray} {fmt : Format} {ps : Array Entry} {pt : Area}
    {named active : Entry} {before : List Entry} {n : Nat}
    (formatEq : format out = fmt) (name : Section.named? out sectionName = .ok (some named))
    (namedBytes : named.file.bytes out = record) (namedDecode : (scan fmt record 4 true).1.head? = some desc)
    (table : Section.rows out true = .ok (pt,ps)) (shape : ps.toList = before ++ [active])
    (absent : ∀ e ∈ before, (e.kind != 4) = true)
    (eligible : (active.kind != 4 || active.extent == 0 || !covered ps active ||
      (active.alignment ≥ 4 && active.alignment &&& (active.alignment-1) != 0)) = false)
    (worlds : mappedNotes out ps active = .ok (List.replicate (n+1) record))
    (runtimeDecode : (scan fmt record active.alignment).1 = [desc]) (valid : validDescriptor desc = true) :
    inspect out = .ok ⟨some (some desc),[desc]⟩ := by
  apply singleRead (pre := before) (post := []) name (by simpa only [formatEq,namedBytes] using namedDecode)
    table (by simpa using shape) _ _ rfl valid
  · apply emptyRows
    intro p hp
    simp [row,absent p hp,pure,Except.pure]
  · apply fromMapped eligible (by simpa only [List.replicate_succ] using worlds)
    intro b hb
    have eq : b = record := by
      rw [← List.replicate_succ] at hb
      exact (List.mem_replicate.mp hb).2
    simpa only [eq,formatEq] using runtimeDecode

end CacheRows

#print axioms CacheRows.inspect_eq
#print axioms CacheRows.rows_append
#print axioms CacheRows.singleRead
#print axioms CacheRows.fromMapped
#print axioms CacheRows.priorSingleRead
