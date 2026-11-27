import Batteries.Tactic.OpenPrivate
import ElfTheory.Interpreter
import Editor.Interpreter

namespace Retained
open Editor Header Interpreter
open private owners sectionFields from Editor.Interpreter

/-- Encode the sole changed directory word as demands for the existing kernel inverse. -/
def word? (n : Nat) (pos : Nat) (bytes : ByteArray) :
    Option (ElfTheory.Coordinates.Request (Fin n) UInt8) := do
  if h : pos + bytes.size ≤ n then
    return (List.finRange bytes.size).map fun i =>
      (.inl ⟨pos+i.val, by have := i.isLt; omega⟩, bytes[i.val])
  else none

/-- Shared original start. Each original reader elects its own end. -/
def source? (src path : ByteArray) (held : List Area) :
    Option (ElfTheory.Coordinates.Request (Fin src.size) UInt8) := do
  let s ← (site src).toOption
  let t ← (rows src true).toOption
  let p ← (firstInterp t).toOption
  let mapped ← (mappedOffset t p).toOption
  let f := format src
  let q := s.entry
  let raw := path.push 0
  guard (q.kind == 1 && 0 < path.size && raw.size < q.file.len && raw.size ≤ p.file.len &&
    p.file.pos == q.file.pos && mapped == q.file.pos && p.file.stop ≤ src.size &&
    src[p.file.stop-1]? == some 0 && q.file.stop ≤ src.size)
  let support ← Dynamic.memorySupport src t.2 s.table.2
  let spans := held ++ Header.fileReaders t.2 support.ranges
  let metadata := [Area.mk 0 (max 64 f.headerSize),t.1,s.table.1,s.names]
  let body := [(q.file.pos,raw)]
  let size := f.putWord q.base (f.rowSize false) raw.size
  guard (!t.1.overlaps s.table.1 && f.headerSize ≤ s.table.1.pos && f.headerSize ≤ t.1.pos &&
    preserves src (metadata ++ owners s t p spans false) body &&
    preserves src (s.names :: owners s t p spans true) [size])
  let symHeld := spans ++ metadata ++ (t.2.toList.filter (·.kind != 1)).map (·.file)
  guard (preserves src [⟨0,src.size⟩] (← (sectionFields src s q.va raw symHeld).toOption))
  word? src.size size.1 size.2

def edit? (src path : ByteArray) (held : List Area := []) : Option ByteArray := do
  let keep ← source? src path held
  let out ← ElfTheory.Interpreter.edit? src.data.toVector path.data.toList keep
  return ⟨out.toArray⟩

open ElfTheory.Interpreter ElfTheory.Coordinates in
/-- From only the original, the kernel re-elects its field and the encoded section
    size holds. Fresh section-name and mapped-name election are exercised separately. -/
theorem from_original {src path : ByteArray} {held : List Area}
    {field : Field (Fin src.size)} {ds keep : Request (Fin src.size) UInt8} (plan : source? src path held = some keep)
    (e : elect src.data.toVector = some field)
    (req : field.requirements path.data.toList = some ds)
    (ok : Consistent (ds ++ keep)) (frame : Framed src.data.toVector (ds ++ keep)) :
    ∃ out : Vector UInt8 src.size, Retained.edit? src path held = some ⟨out.toArray⟩ ∧
      readFile out = some path.data.toList ∧ Satisfies keep out.get := by
  obtain ⟨out, built, read, sat⟩ := realizes _ e req ok frame
  exact ⟨out, by simp [Retained.edit?,plan,built], read, sat⟩

/-- Identity when each requested reading already holds and the other requests
    merely retain original bytes. An independent retirement demand changes this test. -/
def set? (src path : ByteArray) (held : List Area := []) : Option ByteArray :=
  if [named src, printName src, runtime src, mappedName src].all (·.toOption == some path)
  then some src else edit? src path held

theorem unchanged_of_reads (h : Reads src path) : set? src path held = some src := by
  obtain ⟨n,p,k,m⟩ := h
  simp [set?,n,p,k,m,Except.toOption]

end Retained
