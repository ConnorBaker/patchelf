import Named
import FittingNames
import Editor.ResolutionCache
open Editor Editor.Header ResolutionNote FileReading
open private zeros unreferenced storage from Editor.ResolutionNote
namespace CachedSource
set_option linter.unusedSimpArgs false
/-- The consecutive rows skipped by an ordinary effectful inspection do not change its accumulator. -/
private theorem skip {xs ys : List α} {f : α → β → Except String (ForInStep β)} {a}
    (h : ∀ x ∈ xs, f x a = .ok (.yield a)) : forIn (xs++ys) a f = forIn ys a f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.forIn_cons,h x (by simp),ih (fun i hi => h i (by simp [hi])),bind,Except.bind]
private theorem skipped {xs : List α} {f : α → β → Except String (ForInStep β)} {a}
    (h : ∀ x ∈ xs, f x a = .ok (.yield a)) : forIn xs a f = .ok a := by simpa [pure,Except.pure] using skip (ys := []) h

theorem nameAbsent (ss : Array Entry) (pool : ByteArray)
    (other : ∀ e ∈ ss[1:].toList, (StringPool.lookup pool e.nameIndex).toOption.any (· != sectionName)) :
    Section.Scope.lookup? (ss,pool) sectionName = .ok none := by
  unfold Section.Scope.lookup?
  simp only [Subarray.forIn_eq_forIn_toList]
  rw [skipped]
  · rfl
  · intro e he
    have selected := other e he
    cases h : StringPool.lookup pool e.nameIndex with
    | error err => simp [h,Except.toOption] at selected
    | ok name =>
      have diff : name ≠ sectionName := by simpa [h,Except.toOption] using selected
      simp [diff,pure,Except.pure,bind,Except.bind]

theorem emptyRead {out : ByteArray} {pt : Area} {ps : Array Entry}
    (named : Section.named? out sectionName = .ok none) (table : Section.rows out true = .ok (pt,ps))
    (noNotes : ∀ p ∈ ps, p.kind ≠ 4) : inspect out = .ok ⟨none,[]⟩ := by
  simp only [inspect,named,table,Option.map_none,bind,Except.bind]
  rw [←Array.forIn_toList,skipped]
  · rfl
  · intro p hp
    simp [noNotes p (by simpa using hp),pure,Except.pure]

def cleared (row : Entry) (e : Entry) : Entry :=
  if e.base == row.base then ⟨e.base,0,⟨0,0⟩,0,0,0,0,0⟩ else e

/-- One isolated cache record occupies its whole carrier. The removed section is in the middle of the SHT. -/
def writes (f : Format) (s p : Entry) : Writes :=
  [(p.base,zeros (f.stride true)),(s.file.pos,zeros s.file.len),(s.base,zeros (f.stride false))]
private def irrelevant (s p : Entry) := !p.file.overlaps s.file || p.kind == 1

theorem sourceDrop {src : ByteArray} {s p : Entry} {pt st : Area} {ps ss : Array Entry}
    {pre post : List Entry} {support : Dynamic.MemorySupport × List Area} {d : ByteArray} {views : List ByteArray}
    (selected : Section.named? src sectionName = .ok (some s))
    (directory : readDirectory src = .ok ((pt,ps),(st,ss)))
    (owner : [Area.mk 0 (format src).headerSize,pt,st].all (!s.file.overlaps ·))
    (unowned : unreferenced (format src) src ss ((s.base-st.pos)/(format src).stride false) = .ok true)
    (memory : storage src ps ss = .ok support) (middle : s.base+(format src).stride false ≠ st.stop)
    (shape : ps.toList = pre ++ p :: post) (outside : ∀ a ∈ pre ++ post, irrelevant s a)
    (carrier : p.kind = 4 ∧ p.file = s.file ∧ p.file.len = p.extent ∧ s.file.len > 0)
    (record : (scan (format src) (s.file.bytes src) 4).1.head? = some d)
    (exact : encode (format src) d = s.file.bytes src)
    (origins : mappedNotes src ps p = .ok views)
    (matched : views.all (fun b => b.extract 0 b.size == s.file.bytes src && (scan (format src) (b.extract 0 0) p.alignment).2 == 0))
    (framed : preserves src (support.2 ++ (ss.toList.filter (fun t => t.kind != 8 && t.base != s.base)).map (·.file))
      (writes (format src) s p)) (empty : inspect (emit src (writes (format src) s p)) = .ok ⟨none,[]⟩) :
    drop src = .ok (emit src (writes (format src) s p)) := by
  rcases carrier with ⟨kind,loc,extent,len⟩
  have overlap : p.file.overlaps s.file = true := by simp [loc,Area.overlaps,Area.stop,len]
  have sameExtent : s.file.len = p.extent := loc ▸ extent
  have overlapSelf : s.file.overlaps s.file = true := loc ▸ overlap
  have covers : s.file.covers s.file = true := by simp [Area.covers]
  simp only [drop,selected,directory,owner,unowned,memory,Bool.true_and,beq_iff_eq,middle,ite_false,
    bind,Except.bind,pure,Except.pure,Bool.not_true,Bool.false_eq_true]
  rw [←Array.forIn_toList,shape,skip]
  · simp only [List.forIn_cons,overlapSelf,overlap,kind,loc,sameExtent,extent,covers,show (4 : Nat) ≠ 1 by decide,record,exact,origins,matched,Nat.sub_self,
      beq_self_eq_true,Bool.true_and,Bool.and_true,Bool.false_and,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_true,ite_false,bind,Except.bind,pure,Except.pure]
    rw [skipped]
    · have framed' := framed
      have empty' := empty
      unfold writes at framed' empty' ⊢
      rw [← sameExtent]
      simp only [List.cons_append,List.nil_append,framed',empty',ite_true]
      rfl
    · intro a ha
      have h := outside a (by simp [ha])
      rcases Bool.or_eq_true_iff.mp h with free | load
      · simp only [Bool.not_eq_true',beq_iff_eq] at free <;> simp [free,bind,Except.bind,pure,Except.pure]
      · have eq := beq_iff_eq.mp load
        split <;> simp [eq,pure,Except.pure]
  · intro a ha
    have h := outside a (by simp [ha])
    rcases Bool.or_eq_true_iff.mp h with free | load
    · simp [free,pure,Except.pure]
    · have eq := beq_iff_eq.mp load
      split <;> simp [eq,pure,Except.pure]
end CachedSource
