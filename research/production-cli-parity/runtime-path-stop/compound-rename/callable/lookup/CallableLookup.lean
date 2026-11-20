import Patchelf.Elf.PathSymbolNames
import Patchelf.Elf.MappedVersym

namespace CallableLookup
open Patchelf.Elf Patchelf.Elf.ClassView

/-- One defined, unversioned, global/default FUNC is reachable at ordinal 1.
    Loader lookup still consults bloom, bucket, chain hash and the loaded name. -/
structure One where
  name : ByteArray
  value : Nat
  shift : Nat
  bloom : Nat
  chain : Nat
  heads : Array Nat

def One.lookup (t : One) (name : ByteArray) : Option Nat := Id.run do
  let h := (gnuHash name).toNat
  if !t.bloom.testBit (h % 64) || !t.bloom.testBit ((h >>> t.shift) % 64) then return none
  if t.heads[h % t.heads.size]? != some 1 || h / 2 != t.chain / 2 then return none
  return if name = t.name then some t.value else none

theorem One.miss (t : One) (ne : q ≠ t.name) : t.lookup q = none := by
  simp [One.lookup, ne]

theorem One.hash_of_hit (t : One) (hit : t.lookup q = some v) :
    (gnuHash q).toNat / 2 = t.chain / 2 := by
  by_cases mismatch : (gnuHash q).toNat / 2 = t.chain / 2
  · exact mismatch
  · simp [One.lookup, mismatch] at hit

theorem shared_chain (a b : One) (chain : a.chain = b.chain)
    (ha : a.lookup q = some v) (hb : b.lookup r = some w) :
    (gnuHash q).toNat / 2 = (gnuHash r).toNat / 2 := by
  rw [a.hash_of_hit ha, b.hash_of_hit hb, chain]

/-- A finite, complete comparison even when the two sole symbol names differ. -/
theorem queries_iff (a b : One) :
    (∀ q, a.lookup q = b.lookup q) ↔
    a.lookup a.name = b.lookup a.name ∧ a.lookup b.name = b.lookup b.name := by
  constructor
  · exact fun h => ⟨h _, h _⟩
  · intro h q
    by_cases ha : q = a.name
    · exact ha ▸ h.1
    by_cases hb : q = b.name
    · exact hb ▸ h.2
    exact (a.miss ha).trans (b.miss hb).symm

def capture (src : ByteArray) : Except String One := do
  let some s ← pathNameSource src | throw "expected AArch64 DSO"
  let [(4096, roles)] := s.worlds.filter (·.1 == 4096) | throw "expected 4 KiB world"
  let r :: rest := roles | throw "no mapped DYNAMIC"
  need (rest.all fun alt => alt.phtOrigin == r.phtOrigin && alt.rows == r.rows && alt.pool == r.pool)
    "distinct runtime roles in 4 KiB world"
  let f := s.view.format
  let read := s.view.runtimeBytes (some r.layers) src
  let tag := fun n => dynamicValue r.rows n "ambiguous lookup root" "missing lookup root"
  need (!r.rows.any (·.1 == 0x6ffffff0)) "versioned symbol"
  let (2, .gnu shift 1 bloom heads chain) ←
    MappedVersym.gnuLookup f read (← tag 0x6ffffef5) (src.size / 24) 8
    | throw "expected one GNU chain symbol"
  need (bloom.size == 8 && chain.size == 4 && shift < 32 && (← tag 11) == 24) "GNU dimensions"
  let data ← read ((← tag 6) + 24) 24
  need (data[4]? == some 0x12 && data[5]? == some 0 &&
    0 < f.read data 6 2 && f.read data 6 2 < 0xff00 && f.read data 8 8 != 0) "expected defined global FUNC"
  let some name := (StringTable.mk r.pool).lookup (f.read data 0 4) | throw "bad symbol name"
  let buckets := (Array.range (heads.size / 4)).map fun i => f.read heads (4*i) 4
  return ⟨name, f.read data 8 8, shift, f.read bloom 0 8, f.read chain 0 4, buckets⟩

/-- Check extensional equality of the object-local unversioned query at every byte-string name. -/
def equivalent (a b : One) : Bool :=
  a.lookup a.name == b.lookup a.name && a.lookup b.name == b.lookup b.name

theorem equivalent_iff (a b : One) :
    equivalent a b = true ↔ ∀ q, a.lookup q = b.lookup q := by
  simp only [equivalent, Bool.and_eq_true, beq_iff_eq]
  exact (queries_iff a b).symm

end CallableLookup
