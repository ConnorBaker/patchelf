import Patchelf.Elf.ClassCacheNotes
namespace Patchelf.Elf.ClassView

/-- Project a decoded record while retaining parsing, stopping, and error order. -/
theorem recordsIn_walk_filter (select : Nat → Span → Span → Span → Option α) (keep : α → Option β)
    (f : Format) (bytes : ByteArray) (align : Nat → Nat) (n pos : Nat) (acc : List α) :
    recordsIn.walk f bytes (fun k r m d => (select k r m d).bind keep) align pos (acc.filterMap keep) n =
      (recordsIn.walk f bytes select align pos acc n).map (List.filterMap keep) := by
  induction n generalizing pos acc with
  | zero => simp [recordsIn.walk,List.filterMap_reverse,Except.map,pure,Except.pure]
  | succ n ih =>
    simp only [recordsIn.walk.eq_2,Bind.bind,Except.bind,pure,Except.pure]
    split
    · simp [Except.map,List.filterMap_reverse]
    · split
      · simp [Except.map,List.filterMap_reverse]
      · rw [← ih]
        congr 1
        generalize select _ _ _ _ = entry
        cases entry with
        | none => rfl
        | some a => cases h : keep a <;> simp [h]

theorem recordsIn_filter (select : Nat → Span → Span → Span → Option α) (keep : α → Option β) :
    recordsIn f a bs (fun k r m d => (select k r m d).bind keep) =
      (recordsIn f a bs select).map (List.filterMap keep) := by
  unfold recordsIn
  cases admissible : need (bs.size == a.area.len && decide (a.alignment ≥ 4)) "invalid runtime NOTE window" with
  | error e => simp [Bind.bind,Except.bind,Except.map]
  | ok u =>
    cases u
    simp only [Bind.bind,Except.bind]
    exact recordsIn_walk_filter select keep f bs _ _ _ []

private abbrev RawNote := Nat × Span × Span × Span
private def rawNote (k : Nat) (r n d : Span) : Option RawNote := some (k,r,n,d)
private def denote (bs : ByteArray) (w : RawNote) : NoteMeaning :=
  (w.1,w.2.2.1.bytes bs,w.2.2.2.bytes bs)
private def cacheTag (t : NoteMeaning) : Bool :=
  t.1 == nixCacheNoteType.toNat && t.2.1 == nixCacheOwner
private def chosen (a : RuntimeNoteArea) (bs : ByteArray) (w : RawNote) : Option RuntimeCacheNote :=
  if cacheTag (denote bs w) then
    let absolute := fun (s : Span) => Span.mk (a.area.pos+s.pos) s.len
    some ⟨a.segment,a.area,absolute w.2.1,absolute w.2.2.2⟩
  else none

theorem cacheNone_iff (a : RuntimeNoteArea) (f : Format) (src : ByteArray) (ns : List NoteMeaning)
    (read : a.meanings f src = .ok ns) :
    cacheNotesIn f a (a.area.bytes src) = .ok [] ↔
      ns.all (fun t => !(t.1 == nixCacheNoteType.toNat && t.2.1 == nixCacheOwner)) = true := by
  let bs := a.area.bytes src
  let r := recordsIn f a bs rawNote
  have m := recordsIn_filter (f:=f) (a:=a) (bs:=bs) rawNote (fun w => some (denote bs w))
  have c := recordsIn_filter (f:=f) (a:=a) (bs:=bs) rawNote (chosen a bs)
  change (recordsIn f a bs (fun k r n d => (rawNote k r n d).bind fun w => some (denote bs w))) = .ok ns at read
  rw [m] at read
  unfold cacheNotesIn
  change (do let notes ← recordsIn f a bs (fun k r n d => (rawNote k r n d).bind (chosen a bs))
             need (a.sharedOrigin || notes.isEmpty) "mapped cache location depends on the loader page size"
             pure notes) = .ok [] ↔ _
  rw [c]
  cases run : recordsIn f a bs rawNote with
  | error e => simp [run,Except.map] at read
  | ok ws =>
    simp [run,Except.map] at read
    subst ns
    have empty : ws.filterMap (chosen a bs) = [] ↔ ws.all (fun w => !cacheTag (denote bs w)) = true := by
      simp [List.filterMap_eq_nil_iff,chosen]
    cases h : ws.filterMap (chosen a bs) with
    | nil => simpa [Except.map,h,need,Bind.bind,Except.bind,pure,Except.pure,cacheTag,List.all_map,Function.comp_def] using empty
    | cons x xs =>
      cases b : a.sharedOrigin <;> simpa [Except.map,h,b,need,Bind.bind,Except.bind,pure,Except.pure,cacheTag,List.all_map,Function.comp_def] using empty
end Patchelf.Elf.ClassView
