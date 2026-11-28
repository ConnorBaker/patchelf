import ElfTheory.FirstPath

namespace FirstPathEffect
open Editor Editor.Header ElfTheory

private theorem bind_ok {x : Acquisition.Reading α} {k : α → Acquisition.Reading β}
    (h : (x >>= k).run.run v = .ok b) : ∃ a, (k a).run.run v = .ok b := by
  rw [Acquisition.reading_bind] at h
  cases q : x.run.run v with
  | error e => simp [q,bind,Except.bind] at h
  | ok a => exact ⟨a,by simpa [q,bind,Except.bind] using h⟩

/-- The first original bounded table is exactly the named section's bytes,
    even when the mapped table and the linked table select other origins. -/
theorem named_pool (o : Removal.Original src true) :
    o.tables.head? = some (o.root.strings.bytes src) := by
  have h := o.poolRead
  unfold Removal.pools at h
  obtain ⟨_,h⟩ := bind_ok h
  obtain ⟨_,h⟩ := bind_ok h
  obtain ⟨mapped,h⟩ := bind_ok h
  let take (a : Area) : Acquisition.Reading ByteArray := do
    let b ← Acquisition.fetch a
    unless b.size == a.len && a.len > 0 && b[a.len-1]? == some 0 do throw "invalid bounded string table"
    return b
  change (([o.root.strings,o.root.linked,mapped].mapM take).run.run src) = .ok o.tables at h
  simp only [List.mapM,List.mapM.loop,Acquisition.reading_bind] at h
  let valid (a : Area) := (a.bytes src).size == a.len && a.len > 0 && (a.bytes src)[a.len-1]? == some 0
  have read (a : Area) : (take a).run.run src =
      if valid a
      then .ok (a.bytes src) else .error "invalid bounded string table" := by
    unfold take
    rw [Acquisition.reading_bind]
    change ((if _ then _ else _) : Acquisition.Reading ByteArray).run.run src = _
    simp only [View.area_source,valid]
    split <;> rename_i choice <;> simp [choice] <;> rfl
  cases one : valid o.root.strings <;> cases two : valid o.root.linked <;> cases three : valid mapped <;>
    simp only [read,one,two,three,ite_true,ite_false,Bool.false_eq_true,bind,Except.bind] at h
  all_goals first | contradiction | exact congrArg List.head? (Except.ok.inj h).symm

/-- First insertion gains exactly one DYNAMIC row on every valid source. -/
theorem rows_length (p : FirstPath.Plan src name) :
    p.after.length = p.original.rows.length + 1 := by
  obtain ⟨xs,t,h,_⟩ := Dynamic.scanned p.original.scan
  simp [FirstPath.Plan.after,FirstPathSource.active,h]

/-- The DYNAMIC and pool equalities alone already exclude the granted
    represented-path operation. No choice of final directories affects them. -/
theorem incompatible_tables (p : FirstPath.Plan src name) (f : Removal.Original out true)
    (named : p.pool.file = p.original.root.strings)
    (growth : f.tables = [p.payload,p.payload,p.payload]) : f.tables ≠ p.original.tables := by
  intro same
  have e := named_pool p.original
  rw [← same,growth] at e
  have size := congrArg (Option.map ByteArray.size) e
  simp [FirstPath.Plan.payload,named] at size

/-- On a published first insertion both independently read effects follow from
    the actual output contract; the row effect needs no co-location premise. -/
theorem published_effect (p : FirstPath.Plan src name) (f : Removal.Original p.output true)
    (hit : p.Matches f) :
    f.rows.length = p.original.rows.length + 1 ∧
      (p.pool.file = p.original.root.strings → f.tables ≠ p.original.tables) := by
  obtain ⟨_,_,_,_,_,_,_,rows,tables,_⟩ := hit
  exact ⟨rows ▸ rows_length p, fun named => incompatible_tables p f named tables⟩

end FirstPathEffect
