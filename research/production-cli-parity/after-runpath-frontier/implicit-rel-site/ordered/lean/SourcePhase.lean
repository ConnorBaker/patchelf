import Patchelf.Elf.ClassPlacement
import OrderedRelative
open Patchelf.Elf Patchelf.Elf.ClassView
namespace I386CountedRelative
/-- Reuse production's byte-rooted runtime table and its initialized/zero-filled source words. -/
def elect (src : ByteArray) : Except String (List (Nat × Nat)) := do
  let (f,tables) ← runtimeRelocations src
  unless !f.wide && !f.msb && f.field src f.header 0 .machine == 3 do
    throw "not little-endian i386"
  let [table] := tables.toList.filter (·.role == 17) | throw "expected one main REL table"
  let some count := table.relativeCount | throw "expected a counted relative prefix"
  unless table.kind == 17 && count*8 ≤ table.records.size &&
      (List.range count).all (fun i => f.read table.records (8*i+4) 4 % 256 == 8) do
    throw "counted prefix is not entirely R_386_RELATIVE"
  let sites := (List.range count).map fun i => f.read table.records (8*i) 4
  let words := table.relativeAddends.toList.take count
  unless sites.length == words.length do throw "incomplete initial word observation"
  return sites.zip words

/-- A finite representative of the elected initial word observation, zero elsewhere.
    Equality to every elected word below checks consistency of overlapping windows. -/
def materialize (observed : List (Nat × Nat)) : Memory :=
  observed.foldr (fun (site,word) m => write32 m site word) (fun _ => 0)

def phase (observed : List (Nat × Nat)) (bias : Nat) : Except String (List Nat × List (Nat × Nat)) := do
  let sites := observed.map Prod.fst
  let m := materialize observed
  unless initialWords sites m == observed do throw "inconsistent overlapping initial words"
  let (trace,after) := run bias sites m
  return (trace,initialWords sites after)

def interpret (src : ByteArray) (bias : Nat) : Except String (List Nat × List (Nat × Nat)) := do
  phase (← elect src) bias

/-- Physical file layout is absent from the execution once the actual source observation agrees. -/
theorem interpret_congr (a b : ByteArray) (bias : Nat) (same : elect a = elect b) :
    interpret a bias = interpret b bias := by simp only [interpret,same]
end I386CountedRelative
#print axioms I386CountedRelative.interpret_congr
