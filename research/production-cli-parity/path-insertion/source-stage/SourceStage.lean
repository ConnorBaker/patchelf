import Ordered
import PoolRead
import Owners
namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

structure Assignment where
  schema : Schema
  base : Nat
  slot : Slot
  value : Nat

def Assignment.span (a : Assignment) := a.schema.locate a.slot a.base

def Apart (a b : Span) := a.pos+a.len ≤ b.pos ∨ b.pos+b.len ≤ a.pos

def compatible (a : Assignment) (query : Span) := a.span = query ∨ Apart a.span query

def applyEdits (f : Format) (input : ByteArray) (edits : List Assignment) : Except String ByteArray :=
  edits.foldlM (fun b a => f.put b a.schema a.base a.slot a.value) input

def readEdits (src : ByteArray) (f : Format) (edits : List Assignment) (q : Span) : Nat :=
  edits.foldl (fun n a => if a.span.pos = q.pos ∧ a.span.len = q.len then a.value else n) (f.read src q.pos q.len)

theorem scalarQuery (f : Format) (src out : ByteArray) (a : Assignment) (q : Span)
    (fit : Fits a.schema a.base src.size a.slot a.value)
    (w : f.put src a.schema a.base a.slot a.value = .ok out)
    (ok : compatible a q) : f.read out q.pos q.len =
      (if a.span.pos = q.pos ∧ a.span.len = q.len then a.value else f.read src q.pos q.len) := by
  obtain ⟨b,actual,_,fields,_,bytes⟩ := scalar f src a.schema a.base a.slot a.value fit
  rw [w] at actual; cases actual
  by_cases same : a.span.pos = q.pos ∧ a.span.len = q.len
  · rw [if_pos same,←same.1,←same.2]
    simpa only [if_pos rfl] using fields a.slot
  · rw [if_neg same]
    rcases ok with eq | sep
    · exact False.elim (same ⟨congrArg Span.pos eq,congrArg Span.len eq⟩)
    · apply read_frame
      intro j hj
      apply bytes
      change q.pos+j < a.span.pos ∨ a.span.pos+a.span.len ≤ q.pos+j
      unfold Apart at sep
      omega

theorem effect (f : Format) (input : ByteArray) (edits : List Assignment)
    (fits : ∀ a ∈ edits, Fits a.schema a.base input.size a.slot a.value) :
    ∃ out, applyEdits f input edits = .ok out ∧ out.size = input.size ∧
    (∀ q, (∀ a ∈ edits, compatible a q) → f.read out q.pos q.len = readEdits input f edits q) ∧
    (∀ j, (∀ a ∈ edits, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) → out[j]? = input[j]?) := by
  induction edits generalizing input with
  | nil => exact ⟨input,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a edits ih =>
    obtain ⟨mid,w,sz,_,_,bytes⟩ := scalar f input a.schema a.base a.slot a.value (fits a (by simp))
    obtain ⟨out,w',sz',reads,outside⟩ := ih mid (fun z hz => sz ▸ fits z (by simp [hz]))
    refine ⟨out,?_,sz'.trans sz,?_,?_⟩
    · simpa [applyEdits,List.foldlM_cons,w,bind,Except.bind] using w'
    · intro q h
      rw [reads q (fun z hz => h z (by simp [hz]))]
      unfold readEdits
      rw [List.foldl_cons,scalarQuery f input mid a q (fits a (by simp)) w (h a (by simp))]
    · intro j h
      exact (outside j (fun z hz => h z (by simp [hz]))).trans (bytes j (h a (by simp)))

structure PathPlacement where
  ds : Nat
  load : Nat
  dynamic : Span
  strtab : Nat
  strsz : Nat
  stop : Nat
  off : Nat
  addr : Nat
  poolSize : Nat
  oldSize : Nat
  loadSize : Nat
  tag : Nat

def PathPlacement.assignments (p : PathPlacement) (v : View) : List Assignment :=
  let f := v.format
  let sh := v.shBase p.ds
  let ph := v.phBase p.load
  let row := fun i => p.dynamic.pos+i*f.dynamic.size
  [⟨f.sectionTable,sh,.offset,p.off⟩,⟨f.sectionTable,sh,.address,p.addr⟩,⟨f.sectionTable,sh,.fileSize,p.poolSize⟩,
   ⟨f.program,ph,.fileSize,p.loadSize⟩,⟨f.program,ph,.memorySize,p.loadSize⟩,
   ⟨f.dynamic,row p.strtab,.value,p.addr⟩,⟨f.dynamic,row p.strsz,.value,p.poolSize⟩,
   ⟨f.dynamic,row p.stop,.tag,p.tag⟩,⟨f.dynamic,row p.stop,.value,p.oldSize⟩]

/-- Ordinary specialization of the production 3b loop and subsequent four
    individual dynamic-field puts, followed by its real symbol scanner. -/
def originalStage (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (payload : ByteArray) : Except String ByteArray := do
  let f := v.format
  let mut target := src
  for (slot,x) in [(Slot.offset,p.off),(.address,p.addr),(.fileSize,p.poolSize)] do
    target ← f.put target f.sectionTable (v.shBase p.ds) slot x
  for slot in [Slot.fileSize,.memorySize] do
    target ← f.put target f.program (v.phBase p.load) slot p.loadSize
  let base := fun i => p.dynamic.pos+i*f.dynamic.size
  target ← f.put target f.dynamic (base p.strtab) .value p.addr
  target ← f.put target f.dynamic (base p.strsz) .value p.poolSize
  target ← f.put target f.dynamic (base p.stop) .tag p.tag
  target ← f.put target f.dynamic (base p.stop) .value p.oldSize
  transportOwners v src target #[⟨p.ds,pool,⟨p.off,p.poolSize⟩,p.addr,payload⟩]

theorem original_schedule (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (payload : ByteArray) (free : FreeOwners v src p.ds) :
    originalStage v src p pool payload = applyEdits v.format src (p.assignments v) := by
  let m : Move := ⟨p.ds,pool,⟨p.off,p.poolSize⟩,p.addr,payload⟩
  have stays (out : ByteArray) : transportOwners v src out #[m] = pure out := transport_free v src out m free
  dsimp only [m] at stays
  unfold originalStage PathPlacement.assignments applyEdits
  simp only [List.forIn_cons,List.forIn_nil,List.foldlM_cons,List.foldlM_nil,stays,
    bind_assoc,pure_bind]

theorem original_effect (v : View) (src : ByteArray) (p : PathPlacement) (pool : ClassView.Section)
    (payload : ByteArray) (free : FreeOwners v src p.ds)
    (fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value) :
    ∃ out, originalStage v src p pool payload = .ok out ∧ out.size = src.size ∧
    (∀ q, (∀ a ∈ p.assignments v, compatible a q) →
      v.format.read out q.pos q.len = readEdits src v.format (p.assignments v) q) ∧
    (∀ j, (∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) →
      out[j]? = src[j]?) := by
  rw [original_schedule _ _ _ _ _ free]
  exact effect _ _ _ fit
