module
import all Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.ClassView
import all Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Overlap
private def src : ByteArray := ⟨Array.replicate 32 0⟩
private def left : Span := ⟨16,4⟩
private def right : Span := ⟨18,4⟩
private def zeros : ByteArray := ⟨#[0,0,0,0]⟩
private def equalWords : StoredNeeded.Words := [(left,zeros),(right,zeros)]
private def conflict : StoredNeeded.Words := [(left,⟨#[1,2,3,4]⟩),(right,⟨#[9,8,7,6]⟩)]
private def checks : List (String × Bool) := [
  ("different-starts",left.pos != right.pos),
  ("partial-overlap",left.overlaps right),
  ("equal-overlap-license",decide (StoredNeeded.Licensed src equalWords [⟨18,1⟩])),
  ("equal-overlap-frame",(StoredNeeded.emit src equalWords)[18]! == src[18]!),
  ("conflict-license-refuses",!(decide (StoredNeeded.Licensed src conflict []))),
  ("conflict-frame-license-refuses",!(decide (StoredNeeded.Licensed src conflict [⟨18,1⟩]))),
  ("left-first-byte3",(StoredNeeded.emit src conflict)[18]! == 3),
  ("right-first-byte9",(StoredNeeded.emit src conflict.reverse)[18]! == 9),
  ("unlicensed-frame-changes",(StoredNeeded.emit src conflict)[18]! != src[18]!)]
end Overlap
public def main : IO Unit := do
 for (name,ok) in Overlap.checks do
  IO.println s!"{name}: {ok}"
  unless ok do throw (IO.userError name)
