import DedicatedReads
import LoadRoster
import DedicatedDirectory

namespace DedicatedViews
open Editor Editor.Header Editor.ResolutionNote Acquisition DedicatedReads
open private noteEntries from Editor.ResolutionView

def skipped (ps : Array Entry) (p : Entry) : Bool :=
  p.kind != 4 || p.extent == 0 || !covered ps p ||
    (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0)

def Clean (c : Claims) (src : ByteArray) (size : Nat) (f : Format) (ps : Array Entry) (p : Entry) : Prop :=
  skipped ps p ∨ ∃ areas, noteOrigins size ps p = .ok areas ∧ areas ≠ [] ∧
    ∀ a ∈ areas, Reads c (fetch a) (a.bytes src) ∧ (scan f (a.bytes src) p.alignment).1 = []

private theorem unchanged (c : Claims) (xs : List α) (init : β) (step : α → β → Reading (ForInStep β))
    (each : ∀ x ∈ xs, Reads c (step x init) (.yield init)) : Reads c (forIn xs init step) init := by
  induction xs with
  | nil => exact Reads.pure c init
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (each x (.head _)).bind
    exact ih (fun t m => each t (.tail _ m))

private theorem silent (c : Claims) (src : ByteArray) (size : Nat) (head : ByteArray) (ps : Array Entry)
    (program : Reads c (noteEntries head size true) ps)
    (clean : ∀ p ∈ ps.toList, Clean c src size (format head) ps p) :
    Reads c (selectedViews size head (.ok none)) ⟨none,[]⟩ := by
  unfold selectedViews
  apply (Reads.lift c (rfl : (Except.ok none : E (Option Entry)) = .ok none)).bind
  apply (Reads.pure c (none : Option (Option ByteArray))).bind
  apply program.bind
  apply Reads.bind (x := ([] : List ByteArray))
  · rw [← Array.forIn_toList]
    apply unchanged
    intro p hp
    by_cases excluded : skipped ps p
    · unfold skipped at excluded
      simp only [excluded,ite_true]
      exact Reads.pure _ _
    · obtain ⟨areas,origin,nonempty,kept⟩ := (clean p hp).resolve_left excluded
      unfold skipped at excluded
      simp only [excluded]
      apply (Reads.lift c origin).bind
      apply (DedicatedReads.mapM areas (fun a m => (kept a m).1)).bind
      obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have first := (kept a (.head _)).2
      have others : ∀ x ∈ as, (scan (format head) (x.bytes src) p.alignment).1 = [] :=
        fun x m => (kept x (.tail _ m)).2
      simp [first,List.all_eq_true,List.map_map]
      rw [ite_eq_left others]
      exact Reads.pure _ _
  · exact Reads.pure _ _

/-- Read the original page mappings and check all of them with the original format.
    An unrelated or inactive program row has no runtime cache observation. -/
def cleanOriginal (src : ByteArray) (size : Nat) (f : Format) (ps : Array Entry) (p : Entry) : Bool :=
  skipped ps p || (noteOrigins size ps p).toOption.any fun areas =>
    !areas.isEmpty && areas.all (fun a => (scan f (a.bytes src) p.alignment).1.isEmpty)

theorem Clean.from_original {c : Claims} {src : ByteArray} {size : Nat} {f : Format}
    {old projected : Array Entry} {p : Entry} (loads : LoadRoster.loads projected = LoadRoster.loads old)
    (clean : cleanOriginal src size f old p)
    (held : ∀ as, noteOrigins size old p = .ok as → ∀ a ∈ as, Reads c (fetch a) (a.bytes src)) :
    Clean c src size f projected p := by
  have skip : skipped projected p = skipped old p := by simp [skipped,LoadRoster.covered_eq loads]
  unfold Clean
  rw [skip,LoadRoster.origins_eq loads]
  by_cases inactive : skipped old p
  · exact Or.inl inactive
  · cases e : noteOrigins size old p with
    | error msg => simp [cleanOriginal,inactive,e,Except.toOption] at clean
    | ok as =>
      simp [cleanOriginal,inactive,e,Except.toOption,List.all_eq_true] at clean
      exact Or.inr ⟨as,rfl,clean.1,fun a m => ⟨held as e a m,clean.2 a m⟩⟩

/-- The header elects the same string-table ordinal after clearing a different section. -/
theorem stringTable_erased {head : ByteArray} {ss : Array Entry} {labels : Entry} {base : Nat}
    (chosen : Section.stringTable head ss = .ok labels) (survives : labels.base ≠ base) :
    Section.stringTable head (DedicatedDirectory.erasedRows base ss) = .ok labels := by
  unfold Section.stringTable at chosen ⊢
  cases idx : (format head).read head ((format head).pick 50 62) 2 with
  | error msg => simp [idx,bind,Except.bind] at chosen
  | ok i =>
    cases row : ss[i]? with
    | none => simp [idx,row,bind,Except.bind,throw] at chosen
    | some label =>
      have selectedRow := chosen
      simp [idx,row,bind,Except.bind] at chosen
      split at chosen <;> first | contradiction | cases chosen
      simp [DedicatedDirectory.erasedRows,idx,row,Array.getElem?_map,survives,bind,Except.bind] at selectedRow ⊢
      exact selectedRow

/-- Check each surviving original program row at its original page-world origins.
    The cleared program row is inactive without any read of its former bytes. -/
theorem clean_erased {c : Claims} {src : ByteArray} {size : Nat} {f : Format} {ps : Array Entry} {base : Nat}
    (loads : LoadRoster.loads (DedicatedDirectory.erasedRows base ps) = LoadRoster.loads ps)
    (original : ∀ p ∈ ps.toList, p.base ≠ base → cleanOriginal src size f ps p)
    (held : ∀ p ∈ ps.toList, p.base ≠ base → skipped ps p = false →
      ∀ as, noteOrigins size ps p = .ok as → ∀ a ∈ as, Reads c (fetch a) (a.bytes src)) :
    ∀ p ∈ (DedicatedDirectory.erasedRows base ps).toList,
      Clean c src size f (DedicatedDirectory.erasedRows base ps) p := by
  intro p m
  obtain ⟨row,inside,rfl⟩ := (by simpa only [DedicatedDirectory.erasedRows,Array.toList_map,List.mem_map] using m :
    ∃ row ∈ ps.toList, (if row.base = base then DedicatedDirectory.blank row.base else row) = p)
  by_cases killed : row.base = base
  · simp only [killed,ite_true]
    exact .inl (by simp [skipped,DedicatedDirectory.blank])
  · simp only [killed,ite_false]
    cases skip : skipped ps row
    · exact Clean.from_original loads (original row inside killed) (held row inside killed skip)
    · exact .inl (by simpa only [skipped,LoadRoster.covered_eq loads] using skip)

/-- The selected named section is absent, every remaining mapped row independently
    contributes the empty sequence, and the ordinary reader succeeds. -/
theorem absent {c : Claims} {src : ByteArray} {size : Nat} {head : ByteArray}
    {ss ps : Array Entry} {labels : Entry}
    (header : Reads c (fetch ⟨0,64⟩) head) (good : check head = .ok ())
    (sections : Reads c (noteEntries head size false) ss)
    (programs : Reads c (noteEntries head size true) ps)
    (strings : Section.stringTable head ss = .ok labels)
    (pool : Reads c (fetch labels.file) (labels.file.bytes src))
    (names : Section.Scope.lookup? (ss,labels.file.bytes src) sectionName = .ok none)
    (clean : ∀ p ∈ ps.toList, Clean c src size (format head) ps p) :
    Reads c (reading size) (⟨none,[]⟩ : Views) := by
  unfold reading
  apply Reads.bind (x := (head,ss,labels.file))
  · unfold sectionDirectory
    exact header.bind ((Reads.lift c good).bind (sections.bind
      ((Reads.lift c strings).bind (Reads.pure _ _))))
  · apply pool.bind
    dsimp only
    rw [names]
    exact silent c src size head ps programs clean

end DedicatedViews
