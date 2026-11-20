import OriginalGap
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.OS
abbrev Slices := Array (Nat × ByteSlice)
abbrev Values := Array (Nat × ByteArray)
def values (xs : Slices) : Values := xs.map fun (tag,s) => (tag,s.toByteArray)
def included (p : Segment) : Bool :=
  0x60000000 ≤ p.kind && p.kind ≤ 0x6fffffff && p.kind != 0x6474e551 && p.kind != 0x6474e552

def collect (size : Nat) (read : Nat → Nat → ByteArray) (ps : List Segment) (a : Values) : Except String Values := do
  let mut acc := a
  for p in ps do
    if included p then
      unless p.file.within size do throw "OS-specific program payload outside file"
      acc := acc.push (p.kind,read p.file.pos (p.file.pos+p.file.len))
  return acc

private def step (src : ByteArray) (p : Segment) (acc : Slices) : Except String (ForInStep Slices) := do
  if included p then
    unless p.file.within src.size do throw "OS-specific program payload outside file"
    return .yield (acc.push (p.kind,src.toByteSlice p.file.pos (p.file.pos+p.file.len)))
  return .yield acc

private theorem loop (src : ByteArray) (ps : List Segment) (a : Slices) :
    (forIn ps a (step src)).map values = collect src.size src.extract ps (values a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    by_cases live : included p = true
    · by_cases fit : p.file.within src.size = true
      · have room : p.file.pos+p.file.len ≤ src.size := by simpa [Span.within] using fit
        have bytes : (src.toByteSlice p.file.pos (p.file.pos+p.file.len)).toByteArray =
            src.extract p.file.pos (p.file.pos+p.file.len) := by
          simp [ByteArray.toByteSlice,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,ByteSlice.stop,ByteSlice.byteArray,room]
        simpa [collect,List.forIn_cons,step,live,fit,values,bytes,bind,Except.bind,pure,Except.pure] using
          ih (a.push (p.kind,src.toByteSlice p.file.pos (p.file.pos+p.file.len)))
      · simp [collect,List.forIn_cons,step,live,fit,bind,Except.bind,pure,Except.pure,Except.map]
    · simpa [collect,List.forIn_cons,step,live,bind,Except.bind,pure,Except.pure] using ih a

theorem read (h : view src = .ok v) :
    (osPathPayloads src).map values = collect src.size src.extract v.segments.toList #[] := by
  have actual : osPathPayloads src = forIn v.segments.toList (#[] : Slices) (step src) := by
    simp [osPathPayloads,h]
    simp only [bind,Except.bind]
    apply congrArg (fun (f : Segment → Slices → Except String (ForInStep Slices)) => forIn v.segments (#[] : Slices) f)
    funext p acc
    simp [step,included]
  rw [actual,loop]
  simp [values]
end FixedOrigin.OS
#print axioms FixedOrigin.OS.read
