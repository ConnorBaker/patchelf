import IntervalAssignments

namespace SliceSearch
open Editor.Header IntervalAssignments

/-- Each reader supplies ordered alternatives at its own places. Accumulate whole slices. -/
def choices : List (List Writes) → Writes → List Writes
  | [], acc => [acc]
  | g::gs, acc => g.flatMap fun x => choices gs (x++acc)

def visit (accept : Writes → Option α) : List (List Writes) → Writes → Option α
  | [], acc => accept acc
  | g::gs, acc => g.findSome? fun x => visit accept gs (x++acc)

private theorem first_flat (xs : List α) (f : α → List β) (k : β → Option γ) :
    (xs.flatMap f).findSome? k = xs.findSome? (fun a => (f a).findSome? k) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.findSome?_append,List.findSome?_cons,ih]
    cases (f a).findSome? k <;> rfl

theorem ordered (accept : Writes → Option α) (gs : List (List Writes)) (acc : Writes) :
    visit accept gs acc = (choices gs acc).findSome? accept := by
  induction gs generalizing acc with
  | nil => simp [visit,choices]
  | cons g gs ih => simp [visit,choices,first_flat,← ih]

private def advance (src : ByteArray) (held : List Area) : List (List Writes) → Writes → Option ByteArray
  | [], acc => if feasible src acc held then some (emit src acc) else none
  | g::gs, acc => g.findSome? fun a => if feasible src (a++acc) held then advance src held gs (a++acc) else none

private theorem ends_in (gs : List (List Writes)) (acc : Writes) (m : ws ∈ choices gs acc) :
    ∃ pre, ws = pre++acc := by
  induction gs generalizing acc with
  | nil => simp [choices] at m; exact ⟨[],by simpa using m⟩
  | cons _ _ ih =>
    obtain ⟨a,_,more⟩ := List.mem_flatMap.mp m
    obtain ⟨pre,rfl⟩ := ih _ more
    exact ⟨pre++a,by simp⟩

private theorem suffix_ok (pre acc : Writes) (ok : feasible src (pre++acc) held) : feasible src acc held := by
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,List.pairwise_append,List.all_append,preserves] at *
  exact ⟨⟨⟨ok.1.1.1.2.1,ok.1.1.2.2⟩,ok.1.2⟩,ok.2.2⟩

private theorem advance_ordered (src : ByteArray) (held : List Area) (gs : List (List Writes)) (acc : Writes) :
    advance src held gs acc = visit (fun ws => if feasible src ws held then some (emit src ws) else none) gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [advance,visit]
    apply congrArg (fun f => g.findSome? f)
    funext a
    split <;> rename_i h
    · exact ih _
    · rw [ordered]
      symm
      apply List.findSome?_eq_none_iff.mpr
      intro ws m
      have impossible : ¬ feasible src ws held := by
        obtain ⟨pre,rfl⟩ := ends_in gs (a++acc) m
        exact fun ok => h (suffix_ok pre _ ok)
      simp [impossible]

private theorem empty_refuses (src : ByteArray) (held : List Area) (gs : List (List Writes)) (bad : [] ∈ gs) :
    advance src held gs acc = none := by
  rw [advance_ordered,ordered,List.findSome?_eq_none_iff]
  intro ws m
  exfalso
  clear src held
  induction gs generalizing acc with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨a,ha,more⟩ := List.mem_flatMap.mp m
    rcases List.mem_cons.mp bad with rfl | b
    · contradiction
    · exact ih b more

def solve (src : ByteArray) (held : List Area) (gs : List (List Writes)) :=
  if [] ∈ gs then none else advance src held gs []

private theorem solve_eq (src : ByteArray) (held : List Area) (gs : List (List Writes)) :
    solve src held gs = advance src held gs [] := by
  unfold solve
  split <;> simp_all [empty_refuses]

/-- Complete at the finite alternatives and the enrolled source bytes. -/
theorem succeeds (src : ByteArray) (held : List Area) (gs : List (List Writes)) :
    (solve src held gs).isSome ↔ ∃ ws ∈ choices gs [], feasible src ws held := by
  simp [solve_eq,advance_ordered,ordered,List.findSome?_isSome_iff]

theorem realizes {src : ByteArray} {held gs} (h : solve src held gs = some out) :
    ∃ ws ∈ choices gs [], out = emit src ws ∧ out.size = src.size ∧
      (∀ w ∈ ws, (site w).bytes out = w.2) ∧ ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨ws,member,chosen⟩ := List.exists_of_findSome?_eq_some (by simpa [solve_eq,advance_ordered,ordered] using h)
  split at chosen
  · simp only [Option.some.injEq] at chosen
    subst out
    exact ⟨ws,member,rfl,IntervalAssignments.realizes (by assumption)⟩
  · contradiction

def Reads (out : ByteArray) (ws : Writes) := ∀ w ∈ ws, (site w).bytes out = w.2

private theorem readsAppend (a b : Writes) (out : ByteArray) :
    Reads out (a++b) ↔ Reads out a ∧ Reads out b := by unfold Reads; simp only [List.mem_append]; grind

private theorem gather (pred : Writes → Prop) (merge : ∀ a b, pred (a++b) ↔ pred a ∧ pred b)
    (gs : List (List Writes)) (acc : Writes) :
    (∃ ws ∈ choices gs acc, pred ws) ↔ pred acc ∧ ∀ g ∈ gs, ∃ ws ∈ g, pred ws := by
  induction gs generalizing acc with
  | nil => simp [choices]
  | cons g gs ih =>
    simp only [choices,List.mem_flatMap, List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨ws,⟨a,ha,more⟩,sat⟩
      obtain ⟨accSat,tail⟩ := (ih _).mp ⟨ws,more,sat⟩
      obtain ⟨aSat,accSat⟩ := (merge ..).mp accSat
      exact ⟨accSat,⟨a,ha,aSat⟩,tail⟩
    · rintro ⟨accSat,⟨a,ha,aSat⟩,tail⟩
      obtain ⟨ws,more,sat⟩ := (ih _).mpr ⟨(merge ..).mpr ⟨aSat,accSat⟩,tail⟩
      exact ⟨ws,⟨a,ha,more⟩,sat⟩

private theorem bounded (gs : List (List Writes))
    (limits : ∀ g ∈ gs, ∀ a ∈ g, ∀ w ∈ a, (site w).stop ≤ n)
    (acc : Writes) (ok : ∀ w ∈ acc, (site w).stop ≤ n)
    (m : ws ∈ choices gs acc) : ∀ w ∈ ws, (site w).stop ≤ n := by
  induction gs generalizing acc with
  | nil => simpa [choices] using (by simp [choices] at m; subst ws; exact ok : ∀ w ∈ ws, (site w).stop ≤ n)
  | cons g gs ih =>
    obtain ⟨a,ha,more⟩ := List.mem_flatMap.mp m
    exact ih (fun k h => limits k (.tail _ h)) _ (fun w hw =>
      (List.mem_append.mp hw).elim (limits g (.head _) a ha w) (ok w)) more

theorem source_iff (src : ByteArray) (held : List Area) (gs : List (List Writes))
    (limits : ∀ g ∈ gs, ∀ a ∈ g, ∀ w ∈ a, (site w).stop ≤ src.size)
    (bounds : ∀ a ∈ held, a.stop ≤ src.size) :
    (solve src held gs).isSome ↔ ∃ out : ByteArray, out.size = src.size ∧
      (∀ g ∈ gs, ∃ ws ∈ g, Reads out ws) ∧ ∀ a ∈ held, a.bytes out = a.bytes src := by
  rw [succeeds]
  constructor
  · rintro ⟨ws,m,ok⟩
    obtain ⟨size,read,keep⟩ := IntervalAssignments.realizes ok
    exact ⟨_,size,((gather (Reads _) (fun a b => readsAppend a b _) gs []).mp ⟨ws,m,read⟩).2,keep⟩
  · rintro ⟨out,size,groups,keep⟩
    obtain ⟨ws,m,read⟩ := (gather (Reads _) (fun a b => readsAppend a b _) gs []).mpr ⟨by simp [Reads],groups⟩
    exact ⟨ws,m,(IntervalAssignments.feasible_iff (bounded gs limits [] (by simp) m) bounds).mpr ⟨out,size,read,keep⟩⟩

theorem winner (src : ByteArray) (held : List Area) (gs : List (List Writes)) (h : solve src held gs = some out) :
    out.size = src.size ∧ (∀ g ∈ gs, ∃ ws ∈ g, Reads out ws) ∧ ∀ a ∈ held, a.bytes out = a.bytes src := by
  obtain ⟨ws,member,_,size,read,keep⟩ := realizes h
  exact ⟨size,((gather (Reads _) (fun a b => readsAppend a b _) gs []).mp ⟨ws,member,read⟩).2,keep⟩

end SliceSearch
