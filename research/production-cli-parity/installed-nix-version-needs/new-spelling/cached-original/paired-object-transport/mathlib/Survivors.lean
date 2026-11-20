import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace CacheErase
/-- Runtime-only DT_SYMTAB values have no section-table coordinate to transport. -/
def declaredTables (x : MappedPathSet.InitialObjectMeaning) : List Nat :=
  ((x.1.map Prod.fst) ++ x.2.flatMap fun (_,roles) =>
    roles.flatMap fun (declared,_) => declared.map Prod.fst).eraseDups

def kindAt (v : View) (i : Nat) := (v.sections[i]?).map (·.kind)

theorem kindBound {v : View} {i kind : Nat} (known : kindAt v i = some kind) : i < v.sections.size := by
  by_cases h : i < v.sections.size
  · exact h
  · have empty : v.sections[i]? = none := getElem?_neg v.sections i h
    simp [kindAt, empty] at known

structure Certified (src : ByteArray) where
  cache : Nat
  segment : Nat
  notes : Nat
  original : MappedPathSet.InitialObjectMeaning
  acquired : MappedPathSet.initialObjects src = .ok original
  count : Nat
  cacheBound : cache < count
  rowBound : ∀ i ∈ declaredTables original, i < count
  separate : ∀ i ∈ declaredTables original, i ≠ cache

theorem survivor (kind : Nat → Option Nat) (cache i : Nat) (hn : kind cache = some 7)
    (ht : kind i = some 2 ∨ kind i = some 11) : i ≠ cache := by
  rintro rfl
  rw [hn] at ht
  rcases ht with h | h <;> cases h

def qualify (src : ByteArray) : Except String (Certified src) := do
  let p ← (parse src).mapError parseErrorMessage
  let some (cache,some observed) ← ResolutionCache.cacheOwner src p.elf | throw "no owned runtime cache"
  let v ← view src
  let notes ← v.runtimeCacheNotes src
  match result : MappedPathSet.initialObjects src with
  | .error reason => throw reason
  | .ok meaning =>
    let ids := declaredTables meaning
    if h : kindAt v cache = some 7 ∧ ∀ i ∈ ids, kindAt v i = some 2 ∨ kindAt v i = some 11 then
      have intact := fun i (hi : i ∈ ids) => survivor (kindAt v) cache i h.1 (h.2 i hi)
      return ⟨cache,observed.segment,notes.length,meaning,result,v.sections.size,kindBound h.1,
        fun i hi => (h.2 i hi).elim kindBound kindBound,intact⟩
    throw "actual symbol table does not survive cache erase"
end CacheErase
def main (args : List String) : IO Unit := do
  let [input] := args | return
  let witness ← IO.ofExcept (CacheErase.qualify (← IO.FS.readBinFile input))
  IO.println s!"cache-section={witness.cache} runtime-segment={witness.segment} runtime-notes={witness.notes} acquired surviving declared tables={CacheErase.declaredTables witness.original}"
