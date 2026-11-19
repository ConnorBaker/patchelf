import Ordered
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ClassWrites

private def controls (f : Format) : Except String String := do
  let base := 3
  let schema := f.dynamic
  let b := ByteArray.mk (Array.replicate 24 0)
  let x := 0x11223344
  let y := 0x55667788
  let ordered ← f.putFields b schema base [(.tag,x),(.tag,y),(.value,37)]
  need (f.field ordered schema base .tag == y && f.field ordered schema base .value == 37)
    "duplicate update lost the last write"
  let other ← f.putFields b schema base [(.tag,y),(.tag,x),(.value,37)]
  need (ordered != other && f.field other schema base .tag == x) "elected update was commuted"
  let moved ← f.putFields ordered schema (base+1) [(.tag,x)]
  need (f.field moved schema (base+1) .tag == x && f.field moved schema base .tag != y)
    "partial overlap did not affect the old reader"
  let failure := f.putFields b schema base [(.tag,x),(.name,y),(.link,y)]
  let changed := f.putFields b schema base [(.tag,x),(.link,y),(.name,y)]
  let .error a := failure | throw "missing first error"
  let .error c := changed | throw "missing reordered error"
  let .error first := f.put b schema base .name y | throw "impossible field"
  let .error second := f.put b schema base .link y | throw "impossible field"
  need (a == first && c == second && a != c) "wrong first failed scalar"
  let big := 256^f.word
  let .error _ := f.putFields b schema base [(.value,big)] | throw "out-of-width write succeeded"
  return s!"word={f.word} bigEndian={f.msb} same-slot={f.field ordered schema base .tag} partial-original={f.field moved schema base .tag} first-error={a}"

def main : IO Unit := do
  for wide in [false,true] do
    for msb in [false,true] do IO.println (← IO.ofExcept (controls ⟨wide,msb⟩))
