import Shared
open Patchelf.Elf Patchelf.Elf.ClassView
private def f : Format := ⟨true,false⟩
private def v : View := ⟨f,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
private def layer (start size origin : Nat) (readable := true) : LoadPages :=
  ⟨⟨start,size⟩,origin,⟨0,0⟩,readable,true⟩
private def rows (a b : UInt8) := ((ByteArray.mk (Array.replicate 96 0)).set! 0 a).set! 24 b
private def pool : ByteArray := ⟨#[0,65,0,0]⟩
private def observe (bs : ByteArray) (ls : List LoadPages) (addr seed : Nat) (widths : List Nat) := do
  let root := symbolPrefix v bs ls addr f pool (some seed)
  widths.mapM (readSymbolPrefix v bs ls addr f pool root)
private def original (bs : ByteArray) (ls : List LoadPages) (addr : Nat) (widths : List Nat) :=
  widths.mapM fun width => do StoredRunpath.names f (← v.runtimeBytes (some ls) bs addr width) pool
def main : IO Unit := do
  let cases := [
    ("later-long-hole",rows 1 3,[layer 10 24 0],10,[24,48]),
    ("early-invalid-name-before-map",rows 9 3,[layer 10 24 0],10,[24,48]),
    ("zero-out-of-range",rows 1 3,[],2^64+1,[0]),
    ("zero-without-mapping",rows 1 3,[],10,[0,24]),
    ("nonnul-empty-and-partial",rows 1 3,[layer 10 96 0],10,[49,24,25,48,0,49]),
    ("overlapping-second-row",rows 1 9,[layer 10 48 0,layer 34 24 72],10,[24,48]),
    ("missing-later-symbol-name",rows 1 9,[layer 10 48 0],10,[24,48]),
    ("zero-width-prefix-only",rows 1 3,[],10,[0])]
  for (label,bs,ls,addr,widths) in cases do
    let before := original bs ls addr widths
    let after := observe bs ls addr widths.head! widths
    unless reprStr before == reprStr after do throw (IO.userError label)
    IO.println s!"{label} {reprStr before}"
