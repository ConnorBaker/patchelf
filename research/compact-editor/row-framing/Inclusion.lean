import Change
open Editor Header
namespace Editor.Source

def Includes (x y : Except String α) := ∀ v, x = .ok v → y = .ok v
theorem self (x : Except String α) : Includes x x := fun _ => id

theorem then_ {a b : Except String α} {f g : α → Except String β} (h : Includes a b) (k : ∀ x, Includes (f x) (g x)) :
    Includes (a >>= f) (b >>= g) := by
  intro v h'
  cases ha : a with
  | error e => simp [ha,bind,Except.bind] at h'
  | ok x => simpa only [h x ha,bind,Except.bind] using k x v (by simpa only [ha,bind,Except.bind] using h')

theorem row_includes (src : ByteArray) (ws : Writes) (t : TableSpec) (p : Bool) (i : Nat) (e : Entry) :
    Includes (checkedRow false src ws t p i e) (checkedRow true src ws t p i e) := by
  intro v h
  change rowFields src ws t p i e = .ok v at h
  cases hf : rowFrame src ws t p i with
  | error x => unfold checkedRow; rw [if_pos rfl,hf]; exact h
  | ok r =>
    have eq : r = v := Subtype.ext (Except.ok.inj (r.property.symm.trans v.property))
    unfold checkedRow; rw [if_pos rfl,hf,eq]; rfl

private theorem observed (x : Except String α) {v} (h : x = .ok v) : observe x = .ok ⟨v,h⟩ := by
  cases h; rfl
private theorem observed_error (x : Except String α) {v} (h : x = .error v) : observe x = .error v := by
  cases h; rfl

theorem table_includes (src : ByteArray) (ws : Writes) (t : TableSpec) (p : Bool) (es : Array Entry) :
    Includes (tableFacts false src ws t p es) (tableFacts true src ws t p es) := by
  let run (f : Bool) := rowAt f src ws t p es
  have each (i) : Includes (run false i) (run true i) := by
    cases h : es[i]? with
    | none => simp only [run,rowAt,h]; apply self
    | some e => simp only [run,rowAt,h]; exact then_ (row_includes src ws t p i e) (fun _ => self _)
  intro v hv
  cases row : (List.range t.count).mapM (run false) with
  | error e => have bad := observed_error _ row; simp only [run] at bad; simp only [tableFacts,bad,bind,Except.bind] at hv; contradiction
  | ok rs =>
    have rest := mapM_sim _ _ (run true) row (fun i _ => each i)
    have first := observed _ row
    have next := observed _ rest
    unfold tableFacts at hv ⊢
    dsimp only [run] at first next
    simp only [first,next,bind,Except.bind,pure,Except.pure] at hv ⊢
    exact hv
theorem rows_includes (src : ByteArray) (ws : Writes) (p : Bool) (t : Section.Table) :
    Includes (rows false src ws p t) (rows true src ws p t) := by
  unfold rows
  apply then_ (self _)
  rintro ⟨_,_⟩
  apply then_ (self _)
  rintro ⟨_,_⟩
  dsimp only
  by_cases hf : format (src.extract 0 64) = wideLE <;> simp only [hf,↓reduceDIte]
  · apply then_ (self _)
    rintro ⟨t',_⟩
    dsimp only
    by_cases h : (t'.stride == wideLE.stride p && t'.count > 0 && t'.pos+t'.stride*t'.count ≤ src.size) = true <;> simp only [h,↓reduceDIte]
    · apply then_ (table_includes _ _ _ _ _)
      intro a
      exact self _
    · exact self _
  · exact self _

theorem reads_includes (src path : ByteArray) (s : Section.Site) (t : Section.Table) (p : Entry) (ws : Writes) :
    Includes (reads false src path s t p ws) (reads true src path s t p ws) := by
  unfold reads
  apply then_ (rows_includes _ _ _ _)
  intro a
  rcases a with ⟨_⟩
  apply then_ (rows_includes _ _ _ _)
  intro a
  exact self _

theorem public_includes (src path : ByteArray) :
    Includes (withRows false src path) (shorter src path) := by
  unfold shorter withRows
  apply then_ (self _)
  rintro ⟨_,_⟩
  apply then_ (self _)
  rintro ⟨_,_⟩
  apply then_ (self _)
  rintro ⟨_,_⟩
  apply then_ (self _)
  rintro ⟨⟨_,_,_,_⟩,_⟩
  dsimp only
  split
  · apply then_ (self _)
    rintro ⟨_,_⟩
    apply then_ (self _)
    rintro ⟨_,_⟩
    apply then_ (reads_includes _ _ _ _ _ _)
    intro a
    exact self _
  · exact self _

end Editor.Source
