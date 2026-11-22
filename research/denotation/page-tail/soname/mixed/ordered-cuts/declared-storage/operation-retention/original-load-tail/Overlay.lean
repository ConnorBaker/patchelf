import LoadTail
import Patchelf.Elf.FileTrailer

open Patchelf.Elf Patchelf.Elf.ClassView
namespace LoadTail

/-- Source bytes outside the parsed body, plus optionally its unowned holes. -/
def unowned (src : ByteArray) (holes : Bool) := do
  let pe ← (parse src).mapError reprStr
  let split := FileTrailer.split src pe.elf
  let r : FileTrailer.Interval := ⟨split.body.size,src.size⟩
  return (if holes then split.holes.toList else []) ++ [r]

/-- Where this activated source projects an unowned file byte into an old
    LOAD suffix. The cut list only depends on LOAD endpoints. -/
def selected (layers : List LoadPages) (s : Span) (areas : List FileTrailer.Interval) : List Span := Id.run do
  let stop := s.pos + s.len
  let cuts := (s.pos :: stop :: layers.flatMap (fun p =>
    [p.fileVA.pos,p.fileVA.pos+p.fileVA.len,p.zeroVA.pos,p.zeroVA.pos+p.zeroVA.len])).filter
    (fun x => s.pos ≤ x && x ≤ stop) |>.mergeSort
  let mut result := []
  for (a,b) in cuts.zip (cuts.drop 1) do
    if let .file off := initialByte layers a then
      for area in areas do
        let lo := max area.start off
        let hi := min area.stop (off + (b-a))
        if lo < hi then result := ⟨a+(lo-off),hi-lo⟩ :: result
  return result.reverse

/-- Both contexts retain values on addresses enrolled by either context. -/
def overlay (src : ByteArray) (page : Nat) (holes : Bool) := do
  let (v,m,_) ← world src .linuxMain page
  let (_,o,_) ← world src .glibcOpened page
  let areas ← unowned src holes
  return (intervals v src).flatMap (fun s => selected m s areas ++ selected o s areas)

end LoadTail
