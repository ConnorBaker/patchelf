module
public import Patchelf.Elf.StoredRunpathReader
public import Patchelf.Elf.ClassNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem read_parts (reading : read src = .ok (r,ss)) :
    (header src.size).run src = .ok (r.head,ss) ∧
    r.head.rows src = .ok r.rows ∧ r.head.symbol src.size r.rows = .ok r.sym ∧
    names r.head.v.format (r.sym.file.bytes src) (r.head.pool.file.bytes src) = .ok r.names := by
  unfold read at reading
  cases roots : (header src.size).run src with
  | error e => simp [roots,Bind.bind,Except.bind] at reading
  | ok pair =>
    obtain ⟨h,spans⟩ := pair
    cases rows : h.rows src with
    | error e => simp [roots,rows,Bind.bind,Except.bind] at reading
    | ok rs =>
      cases sym : h.symbol src.size rs with
      | error e => simp [roots,rows,sym,Bind.bind,Except.bind] at reading
      | ok sy =>
        cases ns : names h.v.format (sy.file.bytes src) (h.pool.file.bytes src) with
        | error e => simp [roots,rows,sym,ns,Bind.bind,Except.bind] at reading
        | ok n =>
          simp [roots,rows,sym,ns,Bind.bind,Except.bind,Pure.pure,Except.pure] at reading
          cases reading.1
          cases reading.2
          exact ⟨rfl,rows,sym,ns⟩

theorem uniqueValue_filter_paths (a : tag ≠ 15) (b : tag ≠ 29) :
    uniqueValue (rs.filter DynamicRows.retained) tag = uniqueValue rs tag := by
  unfold uniqueValue
  rw [List.filter_filter]
  have same : (fun r : Row => (r.1 == tag) && DynamicRows.retained r) = (fun r => r.1 == tag) := by
    funext r
    by_cases eq : r.1 = tag
    · simp [DynamicRows.retained,eq,a,b]
    · simp [eq]
  rw [same]

theorem Header.symbol_filter_paths (h : Header) :
    h.symbol size (rs.filter DynamicRows.retained) = h.symbol size rs := by
  simp only [Header.symbol,uniqueValue_filter_paths (by decide : 5 ≠ 15) (by decide : 5 ≠ 29),
    uniqueValue_filter_paths (by decide : 6 ≠ 15) (by decide : 6 ≠ 29),
    uniqueValue_filter_paths (by decide : 10 ≠ 15) (by decide : 10 ≠ 29),
    uniqueValue_filter_paths (by decide : 11 ≠ 15) (by decide : 11 ≠ 29)]

def Read.removalSource (r : Read) : RemovalSource :=
  ⟨r.head.v,r.head.dyn,#[⟨r.head.dyn.file,r.rows.toArray⟩],#[]⟩

def Read.removalFrame (r : Read) (ss : List Span) :=
  ss ++ [r.sym.file,r.head.pool.file] ++ r.removalSource.protected

/-- Source-only evidence for the existing whole-record compactor. No emitted
file is read by this predicate. -/
structure RemovalPlan (src : ByteArray) where
  source : Read
  trace : List Span
  reading : read src = .ok (source,trace)
  words : Words
  assigned : DynamicRows.assignments src source.head.v.format ⟨source.head.dyn.file,source.rows.toArray⟩ = .ok words
  licensed : Licensed src words (source.removalFrame trace)
  scan : Prefix src words (source.removalFrame trace) source.head (source.rows.filter DynamicRows.retained)

def removalPlan (src : ByteArray) : Except String (RemovalPlan src) := do
  match reading : read src with
  | .error e => throw e
  | .ok (r,ss) =>
    match assigned : DynamicRows.assignments src r.head.v.format ⟨r.head.dyn.file,r.rows.toArray⟩ with
    | .error e => throw e
    | .ok ws =>
      if licensed : Licensed src ws (r.removalFrame ss) then
        let some scan := prefix? src ws (r.removalFrame ss) r.head (r.rows.filter DynamicRows.retained)
          | throw "source copies do not license stable path removal"
        return ⟨r,ss,reading,ws,assigned,licensed,scan.down⟩
      else throw "path removal conflicts with an elected source read"

/-- Independently stated source conditions for the finite compaction family. -/
structure RemovalAvailable (src : ByteArray) where
  source : Read
  trace : List Span
  reading : read src = .ok (source,trace)
  words : Words
  assigned : DynamicRows.assignments src source.head.v.format ⟨source.head.dyn.file,source.rows.toArray⟩ = .ok words
  licensed : Licensed src words (source.removalFrame trace)
  copied : (prefix? src words (source.removalFrame trace) source.head (source.rows.filter DynamicRows.retained)).isSome

theorem removalPlan_useful (a : RemovalAvailable src) : ∃ p, removalPlan src = .ok p := by
  obtain ⟨r,ss,reading,ws,assigned,licensed,copied⟩ := a
  cases checked : prefix? src ws (r.removalFrame ss) r.head (r.rows.filter DynamicRows.retained) with
  | none => simp [checked] at copied
  | some proof =>
    unfold removalPlan
    split
    · rename_i e bad
      simp [reading] at bad
    · rename_i pair got
      have eq := Except.ok.inj (got.symm.trans reading)
      cases eq
      split
      · rename_i e bad
        simp [assigned] at bad
      · rename_i w gotWords
        have eqw := Except.ok.inj (gotWords.symm.trans assigned)
        cases eqw
        rw [dif_pos licensed]
        simp only [checked]
        exact ⟨_,rfl⟩

def RemovalPlan.output (p : RemovalPlan src) := emit src p.words

theorem RemovalPlan.fresh (p : RemovalPlan src) :
    read p.output = .ok (⟨p.source.head,p.source.rows.filter DynamicRows.retained,p.source.sym,p.source.names⟩,p.trace) := by
  obtain ⟨roots,_,sym,ns⟩ := read_parts p.reading
  apply read_emit roots (fun s mem => by simp [Read.removalFrame,mem]) p.licensed p.scan
  · simpa [Header.symbol_filter_paths] using sym
  · simp [Read.removalFrame]
  · simp [Read.removalFrame]
  · exact ns

theorem RemovalPlan.compact (p : RemovalPlan src) :
    DynamicRows.write src p.words (p.source.removalFrame p.trace) = .ok p.output :=
  DynamicRows.write_useful p.licensed

/-- The actual certified pure removal computes the existing record assignments;
its only checks are the original source and finite proposed byte permissions. -/
def remove (src : ByteArray) : Except String ByteArray := do
  let plan ← removalPlan src
  return plan.output

theorem remove_useful (a : RemovalAvailable src) :
    ∃ p : RemovalPlan src, remove src = .ok p.output ∧
      read p.output = .ok (⟨p.source.head,p.source.rows.filter DynamicRows.retained,p.source.sym,p.source.names⟩,p.trace) := by
  obtain ⟨p,ok⟩ := removalPlan_useful a
  exact ⟨p,by simp [remove,ok,Bind.bind,Except.bind,Pure.pure,Except.pure],p.fresh⟩

end Patchelf.Elf.ClassView.StoredRunpath
