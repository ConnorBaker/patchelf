import Batteries.Tactic.OpenPrivate
import Editor.ResolutionView
import ElfTheory.LinkedOwners
open Editor.Header Acquisition
open private noteEntries from Editor.ResolutionView

namespace DirectoryReaderComparison

abbrev fits (t : TableSpec) (f : Format) (size : Nat) (pg : Bool) :=
  t.stride == f.stride pg && t.count > 0 && t.pos+t.stride*t.count ≤ size

def tableReader (f : Format) (size : Nat) (pg : Bool) (t : TableSpec) (error := "unsupported ELF table") :
    Except String (ByteArray → Except String (Area × Array Entry)) :=
  if fits t f size pg then .ok (entries f size pg t) else .error error

def selectedTable (b : View) (head : ByteArray) (program : Bool) : Except String (Area × Array Entry) := do
  let t ← tableSpec head program
  (← tableReader (format head) b.size program t) (b.read t.pos (t.pos+t.stride*t.count))

theorem table_eq (b : View) (head : ByteArray) (pg : Bool) : table b head pg = selectedTable b head pg := by
  unfold table selectedTable
  cases h : tableSpec head pg with
  | error e => rfl
  | ok t =>
    by_cases fit : fits t (format head) b.size pg <;>
      simp [fits] at fit <;>
      simp [bind,Except.bind,tableReader,fits,fit] <;>
      split <;> rfl

def selectedNotes (head : ByteArray) (size : Nat) (pg : Bool) : Reading (Array Entry) := do
  let t ← liftExcept (tableSpec head pg)
  let raw ← fetch ⟨t.pos,t.stride*t.count⟩
  let bytes ← liftExcept ((tableReader (format head) size pg t).bind (· (raw.extract 0 (t.stride*t.count))))
  return bytes.2

def selectedLinked (head : ByteArray) (size : Nat) (program : Bool) : Reading (Array Entry) := do
  let f := format head
  let t ← liftExcept (tableSpec head program)
  unless t.pos ≥ f.headerSize do throw "unavailable ELF directory"
  let decode ← liftExcept (tableReader f size program t "unavailable ELF directory")
  let rows ← fetch ⟨t.pos,t.count*t.stride⟩
  return (← liftExcept (decode rows)).2

theorem pureBind (a : α) (f : α → Reading β) : (liftExcept (.ok a : Except String α) >>= f) = f a := rfl

theorem note_eq (head : ByteArray) (size : Nat) (pg : Bool) :
    noteEntries head size pg = selectedNotes head size pg := by
  unfold noteEntries selectedNotes
  cases h : tableSpec head pg with
  | error e => rfl
  | ok t =>
    rw [pureBind,pureBind]
    simp only [table_eq,selectedTable,h,bind,Except.bind,Nat.sub_self,Nat.add_sub_cancel_left]

theorem linked_eq (head : ByteArray) (size : Nat) (pg : Bool) :
    ElfTheory.LinkedOwners.entriesAt head size pg = selectedLinked head size pg := by
  unfold ElfTheory.LinkedOwners.entriesAt selectedLinked
  cases tableSpec head pg with
  | error e => rfl
  | ok t =>
    have flags : (t.count > 0 && t.stride == (format head).stride pg && t.pos ≥ (format head).headerSize &&
        t.pos+t.count*t.stride ≤ size) = (fits t (format head) size pg && t.pos ≥ (format head).headerSize) := by
      simp [fits,Bool.and_left_comm,Bool.and_comm,Nat.mul_comm]
    simp only [pureBind,flags]
    by_cases front : t.pos ≥ (format head).headerSize
    · by_cases fit : fits t (format head) size pg
      · simp [front,fit,tableReader,pureBind]
      · simp [front,fit,tableReader]; rfl
    · simp [front]; rfl

def elf (pos stride : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.mk (Array.replicate 160 (0 : UInt8))
  for (i,x) in [(0,127),(1,69),(2,76),(3,70),(4,2),(5,1),(32,pos),(54,stride),(56,1)] do
    b := b.set! i x.toUInt8
  return b

def readings (p s : Nat) :=
  let b := elf p s
  [noteEntries b b.size true,ElfTheory.LinkedOwners.entriesAt b b.size true].map fun x =>
    let result : Sum String Nat := match x.run.run b with | .ok rs => .inr rs.size | .error e => .inl e
    (result, (x.run.spans b).map fun a => (a.pos,a.len))


#guard readings 8 56 == [(.inr 1, [(8,56)]), (.inl "unavailable ELF directory", [])]
#guard readings 72 55 == [(.inl "unsupported ELF table", [(72,55)]), (.inl "unavailable ELF directory", [])]
#guard readings 72 56 == [(.inr 1, [(72,56)]), (.inr 1, [(72,56)])]

end DirectoryReaderComparison
