import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf ClassView StoredNeeded StoredRunpath
namespace BootstrapPath

/-- The two initially null l_info slots after scanning the active rows. Each
    occurrence stores a row pointer, including one whose string index is zero. -/
def Allows (rows : Array Row) : Prop :=
  lastTag? rows Prod.fst 29 = none ∧ lastTag? rows Prod.fst 15 = none

/-- An initially empty glibc slot is overwritten by each matching row in forward order. -/
theorem slotAfterScan (rows : Array Row) (tag : Nat) :
    rows.foldl (fun last r => if r.1 == tag then some r else last) none = lastTag? rows Prod.fst tag := by
  let step := fun (last : Option Row) (r : Row) => if r.1 == tag then some r else last
  suffices ∀ rs : List Row, rs.reverse.toArray.foldl step none = lastTag? rs.reverse.toArray Prod.fst tag by
    simpa [step] using this rows.toList.reverse
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases hit : r.1 = tag <;> simp_all [step,lastTag?]

theorem noOccurrence (boot : Allows rows) {idx : Nat} (member : (tag,idx) ∈ rows) : ¬ pathTag tag := by
  have absent (k : Nat) (h : lastTag? rows Prod.fst k = none) : tag ≠ k := by
    have none := Array.find?_eq_none.mp (Array.findRev?_eq_find?_reverse.symm.trans h)
    simpa using none (tag,idx) (by simpa using member)
  simp [pathTag,absent 29 boot.1,absent 15 boot.2]

/-- At a shared active table this excludes even an occurrence denoting empty text. -/
theorem noRequestedOccurrence (boot : Allows rows) (mode : pathTag tag) :
    ¬ ∃ i, (tag,i) ∈ rows ∧ (StringTable.mk pool).lookup i = some wanted := by
  rintro ⟨i,member,_⟩
  exact noOccurrence boot member mode

/-- Later slots are unconstrained after the first terminator at the shared owner. -/
theorem firstNull {t : Span} {src : ByteArray} {f : Format} {rows : List Row}
    (inside : t.within src.size) (room : rows.length < t.len / f.dynamic.size)
    (live : ∀ r ∈ (rows : List Row), r.1 ≠ 0) :
    let field := fun i key => scalarAt f src (f.dynamic.locate key (t.pos+i*f.dynamic.size))
    let row := fun i => (field i .tag,field i .value)
    (∀ i : Fin rows.length, row i = rows[i]) → (row rows.length).1 = 0 →
      PrintPath.runtimeRows src f t = .ok rows := by
  intro field row agree stop
  simp only [PrintPath.runtimeRows,need,inside,if_true,pure_bind]
  exact active_prefix room (by simpa using agree) live (by simpa using stop)

/-- The complete actual print reader on its direct PT_DYNAMIC branch. The
    bootstrap's PC-relative owner must supply the same active row sequence. -/
theorem readOfSharedTable
    (header : (tables src.size).run src = .ok ((v,ph,sh),reads))
    (owner : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok i)
    (nonempty : ph i .fileSize ≠ 0) (direct : v.i386Pages src = none)
    (tableAt : v.backingWith src.size ph (ph i .address) (ph i .fileSize) = .ok t)
    (origin : t.pos = ph i .offset)
    (shared : PrintPath.runtimeRows src v.format t = .ok bootstrapRows)
    (addr : uniqueValue bootstrapRows 5 = .ok a) (len : uniqueValue bootstrapRows 10 = .ok n)
    (pool : v.backingWith src.size ph a n = .ok s) (boot : Allows bootstrapRows.toArray) :
    PrintPath.read src = .ok (some {}) := by
  simp [PrintPath.read,header,owner,nonempty,direct,PrintPath.direct,tableAt,origin,need,
    shared,addr,len,pool,PrintPath.fromPool,PrintPath.selected,boot.1,boot.2,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

#print axioms slotAfterScan
#print axioms firstNull
#print axioms noOccurrence
#print axioms noRequestedOccurrence
#print axioms readOfSharedTable
end BootstrapPath
