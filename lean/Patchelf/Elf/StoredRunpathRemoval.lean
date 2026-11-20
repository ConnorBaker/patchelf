module
public import Patchelf.Elf.StoredRunpathReader
public import Patchelf.Elf.ClassNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

theorem read_parts (reading : read src = .ok (r,ss)) :
    (header src.size).run src = .ok (r.head,ss) ∧
    r.head.rows src = .ok r.rows ∧ r.head.symbol src.size r.rows = .ok r.sym ∧
    names r.head.v.format (r.sym.file.bytes src) ((r.head.commonPool r.rows).bytes src) = .ok r.names := by
  simp only [read,Bind.bind,Except.bind,Pure.pure,Except.pure] at reading
  repeat' split at reading
  all_goals first | contradiction | (cases reading; exact ⟨by assumption,by assumption,by assumption,by assumption⟩)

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

@[simp] theorem Header.commonPool_filter_paths (h : Header) :
    h.commonPool (rs.filter DynamicRows.retained) = h.commonPool rs := by
  simp only [Header.commonPool,uniqueValue_filter_paths (by decide : 10 ≠ 15) (by decide : 10 ≠ 29)]

theorem Header.symbol_filter_paths (h : Header) :
    h.symbol size (rs.filter DynamicRows.retained) = h.symbol size rs := by
  simp only [Header.symbol,uniqueValue_filter_paths (by decide : 5 ≠ 15) (by decide : 5 ≠ 29),
    uniqueValue_filter_paths (by decide : 6 ≠ 15) (by decide : 6 ≠ 29),
    uniqueValue_filter_paths (by decide : 10 ≠ 15) (by decide : 10 ≠ 29),
    uniqueValue_filter_paths (by decide : 11 ≠ 15) (by decide : 11 ≠ 29)]

def Read.removalSource (r : Read) : RemovalSource :=
  ⟨r.head.v,r.head.dyn,#[⟨r.head.dyn.file,r.rows.toArray⟩],#[]⟩

def Read.removalFrame (r : Read) (ss : List Span) :=
  ss ++ [r.sym.file,r.head.commonPool r.rows] ++ r.removalSource.protected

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

abbrev Election (src : ByteArray) := {rs : Read × List Span // read src = .ok rs}

/-- Either removal policy must license its words and prove precisely the retained scan. -/
def checkRemoved (src : ByteArray) (r : Read) (ws : Words) (frame : List Span)
    (conflict unlicensedScan : String) :
    Except String (PLift (Licensed src ws frame ∧ Prefix src ws frame r.head (r.rows.filter DynamicRows.retained))) := do
  if h : Licensed src ws frame then
    let some scan := prefix? src ws frame r.head (r.rows.filter DynamicRows.retained) | throw unlicensedScan
    return ⟨h,scan.down⟩
  else throw conflict

theorem checkRemoved_ok (h : Licensed src ws frame)
    (copied : (prefix? src ws frame r.head (r.rows.filter DynamicRows.retained)).isSome) :
    ∃ p, checkRemoved src r ws frame e₁ e₂ = .ok p := by
  obtain ⟨proof,ok⟩ := Option.isSome_iff_exists.mp copied
  exact ⟨⟨h,proof.down⟩,by simp [checkRemoved,h,ok,Pure.pure,Except.pure]⟩

def compactAt (src : ByteArray) (e : Election src) : Except String (RemovalPlan src) := do
  let r := e.val.1
  let ss := e.val.2
  let ⟨ws,assigned⟩ ← marked (DynamicRows.assignments src r.head.v.format ⟨r.head.dyn.file,r.rows.toArray⟩)
  let h ← checkRemoved src r ws (r.removalFrame ss) "path removal conflicts with an elected source read"
    "source copies do not license stable path removal"
  return ⟨r,ss,e.property,ws,assigned,h.down.1,h.down.2⟩

def removalPlan (src : ByteArray) := marked (read src) >>= compactAt src

theorem marked_success (ok : (x : Except String α) = .ok a) : marked x = .ok ⟨a,ok⟩ := by cases ok; rfl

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
  change DynamicRows.assignments src r.head.v.format ⟨r.head.dyn.file,r.rows.toArray⟩
    (fun row => Except.ok (DynamicRows.retained row)) = .ok ws at assigned
  obtain ⟨_,ok⟩ := checkRemoved_ok (r := r) (e₁ := "path removal conflicts with an elected source read")
    (e₂ := "source copies do not license stable path removal") licensed copied
  simp [removalPlan,compactAt,marked_success reading,marked_success assigned,ok,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

def RemovalPlan.output (p : RemovalPlan src) := emit src p.words

theorem RemovalPlan.fresh (p : RemovalPlan src) :
    read p.output = .ok (⟨p.source.head,p.source.rows.filter DynamicRows.retained,p.source.sym,p.source.names⟩,p.trace) := by
  obtain ⟨roots,_,sym,ns⟩ := read_parts p.reading
  apply read_emit roots (fun s mem => by simp [Read.removalFrame,mem]) p.licensed p.scan
  · simpa [Header.symbol_filter_paths] using sym
  · simp [Read.removalFrame]
  · simp [Read.removalFrame,Header.commonPool_filter_paths]
  · simpa only [Header.commonPool_filter_paths] using ns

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
