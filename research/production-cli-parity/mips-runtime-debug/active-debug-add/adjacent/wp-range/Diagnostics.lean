import MipsRowScan
import Patchelf.Elf.ClassDynamicRows
import Std.Do.Triple.SpecLemmas
open Patchelf.Elf.ClassView Std.Do
private def bad (extra : Nat) := (Format.mk false false).rows ⟨#[1,0,0,0,2,0,0,0]⟩ ⟨0,8+extra⟩
private def diagnostic (k : Nat) := match bad k with | .error e => some e | .ok _ => none
#guard diagnostic 1 == some "invalid dynamic extent" && diagnostic 0 == some "unterminated dynamic table"
#guard (bad 1).toOption == (bad 0).toOption
example (err : String) : (wp⟦(.error err : Except String Nat)⟧ (fun _ => ⌜False⌝, fun _ => ⌜True⌝, ⟨⟩)).down := True.intro
example (err : String) : (wp⟦(.error err : Except String Nat)⟧ (fun _ => ⌜False⌝, fun s => ⌜s = "unterminated dynamic table"⌝, ⟨⟩)).down ↔ err = "unterminated dynamic table" := Iff.rfl
private def writerError (length : Nat) (tag : Nat) :=
  match (Format.mk false false).placeRow {} ⟨0,length⟩ #[(tag,0)] none 21 0 [] with
  | .error e => some e
  | .ok _ => none
#guard writerError 16 0x70000035 == some "missing spare dynamic row"
#guard writerError 24 0x70000035 == some s!"value or location out of range for {repr Slot.value}"
#guard writerError 24 1 == some s!"value or location out of range for {repr Slot.tag}"
