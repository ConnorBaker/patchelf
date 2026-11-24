import WheelStage
import TableTransport
open Editor Header Dynamic Acquisition FileReading
open private Image Image.ss Image.dynamic Image.dynamicObjects Image.objectValues objectQuery require from Editor.Dynamic

namespace Wheel

private theorem leftEq {x y : Except String α} {k : α → Except String β} (h : x = y) : (x >>= k) = (y >>= k) := h ▸ rfl

private theorem bindSame {x : Reading α} {b : ByteArray} {f g : α → Reading β}
    (h : ∀ a, eval b x = .ok a → eval b (f a) = eval b (g a)) :
    eval b (x >>= f) = eval b (x >>= g) := by
  simp only [evalBind]
  cases e : eval b x with
  | error => rfl
  | ok a => exact h a e

private theorem loopPair {b : ByteArray} {P : α → β → Prop}
    {step : α → γ → Reading (ForInStep γ)} {next : β → γ → Reading (ForInStep γ)}
    {xs : List α} {ys : List β} (len : xs.length = ys.length) (rel : ∀ xy ∈ xs.zip ys, P xy.1 xy.2)
    (stepEq : ∀ x y, P x y → ∀ a, eval b (step x a) = eval b (next y a)) (a : γ) :
    eval b (forIn xs a step) = eval b (forIn ys a next) := by
  induction xs generalizing ys a with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have h := rel (x,y) (by simp)
      simp only [List.forIn_cons,evalBind,stepEq _ _ h]
      cases eval b (next y a) with
      | error => rfl
      | ok z => cases z with
        | done => rfl
        | yield a => exact ih (by simpa using len) (fun z hz => rel _ (by simp [hz])) a

private theorem sameZip (xs : List α) : ∀ z ∈ xs.zip xs, z.1 = z.2 ∧ z.1 ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp
    · exact ⟨(ih z hz).1,List.mem_cons_of_mem _ (ih z hz).2⟩

private def sym (e : Entry) := e.kind != 2 && e.kind != 11
private def indices (s : Entry) (f : Format) := ([:s.file.len / f.pick 16 24] : Std.Legacy.Range)
private def info (s : Entry) (f : Format) (i : Nat) := field f (s.file.pos + f.pick 16 24 * i + f.pick 12 4) 1
private def sourceSections (src : ByteArray) (f : Format) (ss ts : Array Entry) (s t : Entry) : Prop :=
  (sym s = true ∧ sym t = true) ∨
    (s = t ∧ (ss[s.info]? = ts[s.info]? ∨ ∀ i ∈ List.range' 0 (indices s f).size,
      ((eval src (info s f i)).toOption.map (· % 16)) != some 1))

private instance (src : ByteArray) (f : Format) (ss ts : Array Entry) (s t : Entry) :
    Decidable (sourceSections src f ss ts s t) := by unfold sourceSections; infer_instance

private theorem queryFrame (src : ByteArray) (ss ts : Array Entry) (d : Entry)
    (bases : ss.map (·.base) = ts.map (·.base))
    (rel : ∀ st ∈ ss.toList.zip ts.toList, sourceSections src (format ((Area.mk 0 6).bytes src)) ss ts st.1 st.2) :
    eval src (objectQuery ss ⟨d.va,d.file.len⟩ (some d)) = eval src (objectQuery ts ⟨d.va,d.file.len⟩ (some d)) := by
  have owner (i : Nat) : ss[i]?.map (·.base) = ts[i]?.map (·.base) := by
    simpa using congrArg (fun a => a[i]?) bases
  unfold objectQuery
  simp only [evalBind,←Array.forIn_toList]
  change (eval src (forIn _ _ _) >>= _) = (eval src (forIn _ _ _) >>= _)
  apply leftEq
  apply loopPair (by simpa using congrArg Array.size bases) rel
  intro s t h a
  rcases h with ⟨h,k⟩ | ⟨rfl,links⟩
  · simp only [sym] at h k
    simp only [h,k,ite_true]
  · split
    · rfl
    · apply bindSame; intro stride _
      apply bindSame; intro _ _
      simp only [Std.Legacy.Range.forIn_eq_forIn_range',evalBind]
      apply leftEq
      apply loopPair (P := fun i j => i = j ∧ i ∈ List.range' 0 (indices s (format ((Area.mk 0 6).bytes src))).size) rfl (sameZip _)
      rintro i j ⟨rfl,mem⟩ acc
      rcases links with links | none
      · simp only [owner,links]
      · apply bindSame; intro v hv
        have e := none i mem
        change eval src (info s _ i) = .ok v at hv
        rw [hv] at e
        have no : (v % 16 != 1) = true := by simpa [Except.toOption] using e
        apply bindSame; intro own _
        simp only [no,Bool.true_or,ite_true]

/-- An unchanged DYNAMIC window, symbol section ordinals and frame for the file
    ranges actually fetched suffice. A moved linked string table is permitted
    for a symbol table without any defined object candidates. -/
def objectFrame (src : ByteArray) (ws : Writes) (old fresh : Image) :
    Option {os // Image.dynamicObjects old src = .ok os ∧ Image.dynamicObjects fresh (emit src ws) = .ok os} := do
  let ss := Image.ss old
  let ts := Image.ss fresh
  let f := format ((Area.mk 0 6).bytes src)
  let ⟨root,bases,rel⟩ ← verified (Image.dynamic old = Image.dynamic fresh ∧
    ss.map (·.base) = ts.map (·.base) ∧ ∀ st ∈ ss.toList.zip ts.toList, sourceSections src f ss ts st.1 st.2)
  let ⟨os,was⟩ ← acquire (Image.dynamicObjects old src)
  let ⟨fixed⟩ ← verified (Fit.Local.permits (Image.objectValues fresh).run src ws = true)
  have eq : eval src (Image.objectValues old) = eval src (Image.objectValues fresh) := by
    simp only [Image.objectValues,evalBind,root]
    rw [queryFrame src ss ts _ bases rel]
  return ⟨os,was,(Fit.Local.same _ _ _ fixed).trans (eq.symm.trans was)⟩

end Wheel
