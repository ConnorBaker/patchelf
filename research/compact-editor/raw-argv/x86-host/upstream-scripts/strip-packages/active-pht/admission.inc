theorem sameAffine (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area) (support : MemorySupport) (spans : List Area)
    (alignment : Nat) (pageSize newHeader : Option Nat) (writable keepSectionResidue : Bool)
    (first row : Entry) (firstLoad : (ps.toList.filter (·.kind == 1)).head? = some first)
    (firstRow : ps[0]? = some row)
    (affine : ∀ ph, ps.toList.filter (·.kind == 6) = [ph] → ph.va = first.va+row.base) :
    freshPlace src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue =
    former src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue := by
  generalize hp : ps.toList.filter (·.kind == 6) = phs at *
  cases phs with
  | nil => simp only [freshPlace,former,firstLoad,firstRow,hp]; rfl
  | cons ph rest =>
    cases rest with
    | nil =>
      have h := affine ph rfl
      simp only [freshPlace,former,firstLoad,firstRow,hp,h,beq_self_eq_true,Bool.and_true]; rfl
    | cons y ys => simp only [freshPlace,former,firstLoad,firstRow,hp]; rfl
private theorem absentBind {x : Except String α} {k : α → Except String β} {out : β}
    (never : ∀ v, k v ≠ .ok out) : (x >>= k) ≠ .ok out := by
  cases x with | error => intro h; contradiction | ok v => exact never v
private theorem noThrow {msg : String} (out : α) : (throw msg : E α) ≠ .ok out := by intro h; contradiction
private theorem noFailBind {k : Unit → E α} {why : String} {out : α} : (require false why >>= k) ≠ .ok out := by intro h; contradiction
private theorem noIf {p : Prop} [Decidable p] {a b : E α} {out : α} (ha : a ≠ .ok out) (hb : b ≠ .ok out) :
    (if p then a else b) ≠ .ok out := by split <;> assumption
private theorem impossible (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (support : MemorySupport) (spans : List Area) (alignment : Nat) (pageSize newHeader : Option Nat)
    (writable keepSectionResidue : Bool) (first row ph : Entry)
    (firstLoad : (ps.toList.filter (·.kind == 1)).head? = some first)
    (firstRow : ps[0]? = some row) (explicit : ps.toList.filter (·.kind == 6) = [ph])
    (bad : ph.va ≠ first.va+row.base) (out) :
    former src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue ≠ .ok out := by
  have h : (ph.va == first.va + row.base) = false := beq_eq_false_iff_ne.mpr bad
  simp only [former,firstLoad,firstRow,explicit,h,Bool.and_false,Bool.false_and]
  repeat' first
    | exact noFailBind
    | exact noThrow _
    | apply noIf
    | (apply absentBind; intro v)
    | (split <;> try contradiction)
    | rfl
    | contradiction
/-- One former success certifies identical choices, including failed retries, on
    that original program directory for every argument to the allocator. -/
theorem sameAfterSuccess {src payload : ByteArray} {ps ss : Array Entry} {metadata : List Area}
    {support : MemorySupport} {spans : List Area} {alignment : Nat} {pageSize newHeader : Option Nat}
    {writable keepSectionResidue : Bool} {out}
    (old : former src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue = .ok out)
    (src' payload' ss' metadata' support' spans' alignment' page' header' writable' residue') :
    freshPlace src' payload' ps ss' metadata' support' spans' alignment' page' header' writable' residue' =
    former src' payload' ps ss' metadata' support' spans' alignment' page' header' writable' residue' := by
  cases hl : (ps.toList.filter (·.kind == 1)).head? with
  | none => simp [former,hl,throw,throwThe] at old
  | some first =>
    cases hr : ps[0]? with
    | none => simp [former,hl,hr,throw,throwThe] at old
    | some row =>
      apply sameAffine _ _ _ _ _ _ _ _ _ _ _ _ first row hl hr
      intro ph one
      apply Classical.byContradiction
      intro bad
      exact impossible _ _ _ _ _ _ _ _ _ _ _ _ first row ph hl hr one bad _ old

theorem retains {src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue out}
    (old : former src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue = .ok out) :
    freshPlace src payload ps ss metadata support spans alignment pageSize newHeader writable keepSectionResidue = .ok out :=
  (sameAfterSuccess old _ _ _ _ _ _ _ _ _ _ _).trans old
#print axioms retains
end Editor.Dynamic
