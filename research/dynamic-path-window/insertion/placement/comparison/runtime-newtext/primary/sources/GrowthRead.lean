import Field

/-! One size-polymorphic executable reader with constructor-derived successful
replay. Bounds failures may become successes after growth, so arbitrary catch
is deliberately absent. This module contains no ELF-specific reader/writer. -/
namespace ElfDenotation.Growth

structure Buffer where
  size : Nat
  bytes : Bytes size

namespace Buffer
def byte (b : Buffer) (i : Nat) : UInt8 :=
  if h : i < b.size then b.bytes ⟨i,h⟩ else 0

def ofByteArray (b : ByteArray) : Buffer := ⟨b.size, fromByteArray b⟩
def toByteArray (b : Buffer) : ByteArray := ElfDenotation.toByteArray b.bytes

/-- Convert the suffix once, outside the indexed byte interpretation. Array
indexing gives the same bytes without walking a List for every observation. -/
def appendBytes (b : Buffer) (suffix : List UInt8) : Buffer :=
  let appended := suffix.toArray
  ⟨b.size + suffix.length, fun i =>
    if h : i.val < b.size then b.bytes ⟨i.val,h⟩
    else appended[i.val-b.size]'(by change i.val-b.size < suffix.length; have := i.isLt; omega)⟩

/-- Exact pointwise refinement of the original list-indexed denotation.
This is a theorem about the single executable append, not a second backend. -/
theorem appendBytes_list_denotation (b : Buffer) (suffix : List UInt8) :
    (b.appendBytes suffix).bytes = (fun (i : Fin (b.size+suffix.length)) =>
      if h : i.val < b.size then b.bytes ⟨i.val,h⟩
      else suffix[i.val-b.size]'(by have := i.isLt; omega)) := by
  funext i
  simp only [appendBytes, List.getElem_toArray]

@[simp] theorem appendBytes_size (b : Buffer) (suffix : List UInt8) :
    (b.appendBytes suffix).size = b.size + suffix.length := rfl

theorem appendBytes_byte (b : Buffer) (suffix : List UInt8) (i : Nat)
    (inside : i < b.size) : (b.appendBytes suffix).byte i = b.byte i := by
  have larger : i < b.size + suffix.length := by omega
  simp [byte, appendBytes, inside, larger]
end Buffer

structure Span (width : Nat) where
  offset : Nat
  deriving Repr, BEq, DecidableEq

namespace Span
def Fits (span : Span width) (b : Buffer) : Prop := span.offset + width ≤ b.size
instance (span : Span width) (b : Buffer) : Decidable (span.Fits b) :=
  inferInstanceAs (Decidable (span.offset + width ≤ b.size))

def field (span : Span width) (b : Buffer) (fits : span.Fits b) : Field b.size width :=
  ⟨span.offset, fits⟩

def update (span : Span width) (b : Buffer) (fits : span.Fits b)
    (value : Fin width → UInt8) : Buffer :=
  ⟨b.size, (span.field b fits).putBytes b.bytes value⟩

@[simp] theorem update_size (span : Span width) (b : Buffer) (fits : span.Fits b)
    (value : Fin width → UInt8) : (span.update b fits value).size = b.size := rfl

theorem update_byte_frame (span : Span width) (b : Buffer) (fits : span.Fits b)
    (value : Fin width → UInt8) (i : Nat)
    (outside : i < span.offset ∨ span.offset + width ≤ i) :
    (span.update b fits value).byte i = b.byte i := by
  by_cases inside : i < b.size
  · simpa [Buffer.byte, update, inside, field] using
      (span.field b fits).putBytes_frame b.bytes value ⟨i,inside⟩ outside
  · simp [Buffer.byte, update, inside]
end Span

structure Outcome (α : Type) where
  value : Except String α
  support : List Nat

structure GrowRead (α : Type) where
  run : Buffer → Outcome α
  bounded : ∀ b i, i ∈ (run b).support → i < b.size
  replay : ∀ source target value, (run source).value = .ok value →
    source.size ≤ target.size →
    (∀ i ∈ (run source).support, source.byte i = target.byte i) →
    run target = run source

namespace GrowRead
variable {α β : Type}

def pure (value : α) : GrowRead α where
  run _ := ⟨.ok value, []⟩
  bounded _ _ member := by cases member
  replay _ _ _ _ _ _ := rfl

def fail (message : String) : GrowRead α where
  run _ := ⟨.error message, []⟩
  bounded _ _ member := by cases member
  replay _ _ _ success _ _ := by cases success

def bindRun (first : GrowRead α) (next : α → GrowRead β) (b : Buffer) : Outcome β :=
  let one := first.run b
  match one.value with
  | .error e => ⟨.error e, one.support⟩
  | .ok value =>
    let two := (next value).run b
    ⟨two.value, one.support ++ two.support⟩

def bind (first : GrowRead α) (next : α → GrowRead β) : GrowRead β where
  run := bindRun first next
  bounded b i member := by
    cases firstValue : (first.run b).value with
    | error e => exact first.bounded b i (by simpa [bindRun, firstValue] using member)
    | ok value =>
      have branches : i ∈ (first.run b).support ∨ i ∈ ((next value).run b).support := by
        simpa [bindRun, firstValue] using member
      exact branches.elim (first.bounded b i) ((next value).bounded b i)
  replay source target value success grows agrees := by
    cases firstValue : (first.run source).value with
    | error e => simp [bindRun, firstValue] at success
    | ok item =>
      have firstAgrees : ∀ i ∈ (first.run source).support,
          source.byte i = target.byte i := by
        intro i member
        exact agrees i (by simp [bindRun, firstValue, member])
      have secondAgrees : ∀ i ∈ ((next item).run source).support,
          source.byte i = target.byte i := by
        intro i member
        exact agrees i (by simp [bindRun, firstValue, member])
      have secondValue : ((next item).run source).value = .ok value := by
        simpa [bindRun, firstValue] using success
      have firstSame := first.replay source target item firstValue grows firstAgrees
      have secondSame := (next item).replay source target value secondValue grows secondAgrees
      simp [bindRun, firstSame, firstValue, secondSame]

instance : Monad GrowRead where
  pure := pure
  bind := bind

def lift (value : Except String α) : GrowRead α :=
  match value with
  | .ok value => pure value
  | .error error => fail error

def require (condition : Bool) (message : String) : GrowRead Unit :=
  if condition then pure () else fail message

def checkSpan (span : Span width) : GrowRead (Span width) where
  run b := if span.Fits b then ⟨.ok span, []⟩
    else ⟨.error "span exceeds file", []⟩
  bounded b i member := by
    by_cases h : span.Fits b <;> simp [h] at member
  replay source target value success grows _ := by
    have valid : span.Fits source := by
      by_contra invalid
      simp [invalid] at success
    have larger : span.Fits target := by dsimp [Span.Fits] at valid ⊢; omega
    simp [valid, larger]

def readSpan (span : Span width) : GrowRead (Fin width → UInt8) where
  run b := if span.Fits b then
      ⟨.ok (fun i => b.byte (span.offset+i.val)),
        (List.finRange width).map (fun i => span.offset+i.val)⟩
    else ⟨.error "span exceeds file", []⟩
  bounded b i member := by
    by_cases h : span.Fits b
    · simp only [h, ↓reduceIte] at member
      obtain ⟨j, _, offset⟩ := List.mem_map.mp member
      have := j.isLt
      dsimp [Span.Fits] at h
      omega
    · simp [h] at member
  replay source target value success grows agrees := by
    have valid : span.Fits source := by
      by_contra invalid
      simp [invalid] at success
    have larger : span.Fits target := by dsimp [Span.Fits] at valid ⊢; omega
    have same : (fun i : Fin width => target.byte (span.offset+i.val)) =
        (fun i : Fin width => source.byte (span.offset+i.val)) := by
      funext i
      exact (agrees _ (by simp [valid])).symm
    simp [valid, larger, same]

theorem replay_appendBytes (reader : GrowRead α) (source : Buffer)
    (suffix : List UInt8) (value : α) (success : (reader.run source).value = .ok value) :
    reader.run (source.appendBytes suffix) = reader.run source :=
  reader.replay source _ value success (by simp) (fun i member =>
    (source.appendBytes_byte suffix i (reader.bounded source i member)).symm)

theorem checkSpan_success (span : Span width) (b : Buffer) (value : Span width)
    (success : ((checkSpan span).run b).value = .ok value) : span.Fits b ∧ value = span := by
  by_cases fits : span.Fits b
  · simpa [checkSpan, fits] using success.symm
  · simp [checkSpan, fits] at success

theorem readSpan_field (span : Span width) (b : Buffer) (fits : span.Fits b) :
    ((readSpan span).run b).value = .ok ((span.field b fits).getBytes b.bytes) := by
  simp only [readSpan, fits, ↓reduceIte]
  congr 1
  funext i
  have inside : span.offset+i.val < b.size := by
    have := i.isLt
    dsimp [Span.Fits] at fits
    omega
  simp [Buffer.byte, inside, Span.field, Field.getBytes, Field.index]

theorem replay_update (reader : GrowRead α) (source : Buffer)
    (span : Span width) (fits : span.Fits source) (payload : Fin width → UInt8)
    (value : α) (success : (reader.run source).value = .ok value)
    (outside : ∀ i ∈ (reader.run source).support,
      i < span.offset ∨ span.offset+width ≤ i) :
    reader.run (span.update source fits payload) = reader.run source :=
  reader.replay source _ value success (by simp) (fun i member =>
    (span.update_byte_frame source fits payload i (outside i member)).symm)

#print axioms Buffer.appendBytes_list_denotation
#print axioms bind
#print axioms readSpan
#print axioms replay_appendBytes
#print axioms replay_update
end GrowRead
end ElfDenotation.Growth
