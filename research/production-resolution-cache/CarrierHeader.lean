import Editor.Header

namespace DedicatedDirectory
open Editor.Header

def blankBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def shortened (p : Entry) (shift width : Nat) : Entry :=
  {p with file := ⟨p.file.pos+shift,width⟩, va := p.va+shift, extent := width}

/-- All eight fields of the gABI program header, including the physical address omitted by Entry.
    The class determines the position of flags and the width of the five central fields. -/
def wireProgram (f : Format) (p : Entry) (physical : ByteArray) : ByteArray :=
  let w := fun x => f.encode x f.width
  let fields := w p.file.pos ++ (w p.va ++ (physical ++ (w p.file.len ++ w p.extent)))
  let k := f.encode p.kind 4
  let flags := f.encode p.info 4
  let align := w p.alignment
  if f.wide then k ++ (flags ++ (fields ++ align)) else k ++ (fields ++ (flags ++ align))

def represents (f : Format) (p : Entry) (size : Nat) : Prop :=
  p.kind < 256^4 ∧ p.info < 256^4 ∧ p.file.pos < f.limit ∧ p.va < f.limit ∧
  p.file.len < f.limit ∧ p.extent < f.limit ∧ p.alignment < f.limit ∧
  p.nameIndex = 0 ∧ p.file.stop ≤ size

private instance (f : Format) (p : Entry) (size : Nat) : Decidable (represents f p size) := by
  unfold represents; infer_instance

def physicalAt (src : ByteArray) (p : Entry) :=
  let f := format src
  let pos := p.base+f.physical
  src.extract pos (pos+f.width)

def shiftedPhysical? (f : Format) (pa : ByteArray) (shift : Nat) : Option ByteArray := do
  if shift = 0 then return pa
  let old ← (f.read pa 0 f.width).toOption
  guard (old+shift < f.limit)
  return f.encode (old+shift) f.width

def header? (src : ByteArray) (p : Entry) (shift width : Nat) : Option ByteArray :=
  let f := format src
  let pa := physicalAt src p
  let next := shortened p shift width
  if represents f next src.size ∧ pa.size = f.width then
    (shiftedPhysical? f pa shift).map (wireProgram f next)
  else none

end DedicatedDirectory
