import SourceStage
namespace Patchelf.Research.RetainedSegments
open Elf ClassView ClassWrites ProductionInsertion SourceStage

def foreign (s : Segment) : Bool :=
  s.kind != 0 && s.kind != 1 && s.kind != 2 && s.kind != 3 &&
  s.kind != 6 && s.kind != 0x6474e552

/-- Source span policy; excludes all actual scalar writes and final pool storage. -/
structure Resources (v : View) (source : ByteArray) (p : PathPlacement) (payload : ByteArray) : Prop where
  inside : ∀ s ∈ v.segments, foreign s = true → s.file.pos+s.file.len ≤ source.size
  fields : ∀ s ∈ v.segments, foreign s = true → ∀ a ∈ p.assignments v, Apart a.span s.file
  pool : ∀ s ∈ v.segments, foreign s = true → Apart ⟨p.off,payload.size⟩ s.file

instance (a b : Span) : Decidable (Apart a b) := by unfold Apart; infer_instance

/-- Executable source-only admission for these retained spans. -/
def admitted (v : View) (source : ByteArray) (p : PathPlacement) (payload : ByteArray) : Bool :=
  v.segments.all fun s => if foreign s then
    decide (s.file.pos+s.file.len ≤ source.size) &&
    (p.assignments v).all (fun a => decide (Apart a.span s.file)) &&
    decide (Apart ⟨p.off,payload.size⟩ s.file)
  else true

theorem admitted_sound (v : View) (source : ByteArray) (p : PathPlacement) (payload : ByteArray)
    (ok : admitted v source p payload = true) : Resources v source p payload := by
  have each (s : Segment) (mem : s ∈ v.segments) (keep : foreign s = true) :
      s.file.pos+s.file.len ≤ source.size ∧
      (∀ a ∈ p.assignments v, Apart a.span s.file) ∧ Apart ⟨p.off,payload.size⟩ s.file := by
    obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp mem
    have h := Array.all_eq_true.mp ok i hi
    simp only [eq,keep,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  exact ⟨fun s mem keep => (each s mem keep).1,
    fun s mem keep => (each s mem keep).2.1,fun s mem keep => (each s mem keep).2.2⟩

private theorem bytes_beq (b : ByteArray) : (b == b) = true := by
  cases b with
  | mk a =>
    change (a == a) = true
    simp

/-- Whole source spans, not merely endpoints, survive both real write stages. -/
theorem bytes_retained (v : View) (source staged : ByteArray) (p : PathPlacement) (payload : ByteArray)
    (sameSize : staged.size = source.size)
    (frame : ∀ j, (∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) → staged[j]? = source[j]?)
    (fit : p.off+payload.size ≤ source.size) (g : Resources v source p payload)
    (s : Segment) (member : s ∈ v.segments) (keep : foreign s = true) :
    s.file.bytes (copyPool payload staged p.off) = s.file.bytes source := by
  have inside := g.inside s member keep
  have copiedSize : (copyPool payload staged p.off).size = source.size :=
    (copy_size _ _ _ (sameSize ▸ fit)).trans sameSize
  unfold Span.bytes
  apply (ByteArray.extract_eq_extract_iff_getElem (copiedSize ▸ inside) inside).2
  intro k hk
  have index : s.file.pos+k < source.size := by omega
  have cp := copy_frame payload staged p.off (s.file.pos+k) (sameSize ▸ fit) (by
    have apart := g.pool s member keep
    dsimp only [Apart] at apart
    omega)
  have st := frame (s.file.pos+k) (by
    intro a ha
    have apart := g.fields s member keep a ha
    dsimp only [Apart] at apart
    omega)
  have eq := cp.trans st
  rw [getElem?_pos (copyPool payload staged p.off) (s.file.pos+k) (by omega),
    getElem?_pos source (s.file.pos+k) index] at eq
  exact Option.some.inj eq

/-- Directly reusable actual byte-comparison guard, including ByteArray's real BEq. -/
theorem retained_guard (v : View) (source staged : ByteArray) (p : PathPlacement) (payload : ByteArray)
    (sameSize : staged.size = source.size)
    (frame : ∀ j, (∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) → staged[j]? = source[j]?)
    (fit : p.off+payload.size ≤ source.size) (g : Resources v source p payload)
    (s : Segment) (member : s ∈ v.segments) (keep : foreign s = true) :
    (s.file.bytes source == s.file.bytes (copyPool payload staged p.off)) = true := by
  rw [bytes_retained v source staged p payload sameSize frame fit g s member keep]
  exact bytes_beq _

/-- Source-only byte success for the actual production scalar/owner stage followed by its pool copy. -/
theorem original_retained (v : View) (source : ByteArray) (p : PathPlacement)
    (pool : ClassView.Section) (payload : ByteArray) (free : FreeOwners v source p.ds)
    (fits : ∀ a ∈ p.assignments v, Fits a.schema a.base source.size a.slot a.value)
    (fit : p.off+payload.size ≤ source.size) (g : Resources v source p payload) :
    ∃ staged, originalStage v source p pool payload = .ok staged ∧
      ∀ s ∈ v.segments, foreign s = true →
        (s.file.bytes source == s.file.bytes (copyPool payload staged p.off)) = true := by
  obtain ⟨staged,built,size,_,frame⟩ := original_effect v source p pool payload free fits
  exact ⟨staged,built,fun s member keep => retained_guard v source staged p payload size frame fit g s member keep⟩

/-- Identical final retained-segment loop from ClassView.insertDynamicString. -/
def check (v checked : View) (input target : ByteArray) : Except String Unit := do
  for i in [:v.segments.size] do
    let some old := v.segments[i]? | .error "source segment"
    if foreign old then
      let some new := checked.segments[i]? | .error "target segment"
      need (old.file.bytes input == new.file.bytes target) "retained segment bytes differ"

private theorem loop_ok (xs : List Nat) {β : Type} (x : β) (step : Nat → β → Except String (ForInStep β))
    (good : ∀ i ∈ xs, step i x = .ok (.yield x)) : forIn xs x step = .ok x := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons,good i (by simp)]
    exact ih (fun j hj => good j (by simp [hj]))

/-- Metadata readback is a separately derived interface, not source applicability. -/
theorem check_success (v checked : View) (input target : ByteArray)
    (files : ∀ i (hi : i < v.segments.size), foreign v.segments[i] = true →
      ∃ new, checked.segments[i]? = some new ∧ new.file = v.segments[i].file)
    (bytes : ∀ s ∈ v.segments, foreign s = true →
      (s.file.bytes input == s.file.bytes target) = true) :
    check v checked input target = .ok () := by
  unfold check
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have step : ∀ i ∈ List.range' 0 (Std.Legacy.Range.size [:v.segments.size]) 1,
      (do
        let some old := v.segments[i]? | .error "source segment"
        if foreign old then
          let some new := checked.segments[i]? | .error "target segment"
          need (old.file.bytes input == new.file.bytes target) "retained segment bytes differ"
        pure (ForInStep.yield ())) = (.ok (.yield ()) : Except String (ForInStep PUnit)) := by
    intro i hi
    have bound : i < v.segments.size := by simpa [Std.Legacy.Range.size] using hi
    rw [Array.getElem?_eq_getElem bound]
    dsimp only
    by_cases keep : foreign v.segments[i] = true
    · obtain ⟨new,read,same⟩ := files i bound keep
      simp only [keep,ite_true,read,same]
      rw [bytes _ (Array.mem_of_getElem rfl) keep]
      rfl
    · simp only [keep,pure_bind]
      rfl
  have run := loop_ok _ PUnit.unit (fun i (_ : PUnit) => _) step
  simp only [bind, Except.bind, pure, Except.pure] at run ⊢
  rw [run]
end Patchelf.Research.RetainedSegments
