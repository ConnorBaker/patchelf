import NameOnlyRuntimeCore
import HashPayload
import Hash

namespace ElfDenotation.RuntimeEmptyGNU
open Growth ScalarDescriptionProbe NameOnly.RuntimeCore Replacement.HashCapture

/-- Project the dimensions and unique bucket from one backed ELF64 GNU hash prefix. -/
def atAddress (src : Buffer) (order : ByteOrder) (ps : List Program) (address : Nat) :
    Except String (List Nat) := do
  let extent ← mapExtent src ps address 28
  let h ← readWords32Order order src extent.offset 4
  require (h[0]! == 1 && h[2]! == 1 && h[3]!.toNat < 32) "outside one-bucket/one-Bloom-word profile"
  let bucket ← readWords32Order order src (extent.offset+24) 1
  require (bucket[0]! == 0) "nonempty GNU bucket requires lookup"
  return []

def observe (src : Buffer) : Except String (List Nat) := do
  let (order,h) ← runtimeHeader src
  let ps ← readPrograms src order h
  let rows ← readDynamic src order ps
  let some address ← selector rows 0x6ffffef5 | throw "missing DT_GNU_HASH"
  atAddress src order ps address

/-- Every completion of the observed dimensions and bucket agrees in the existing lookup.
    The names, eligibility, Bloom value, symbol count and chain are unconstrained. -/
theorem empty_lookup (table : SymbolHash.GNU) (names eligible query)
    (buckets : table.buckets = 1) (bloom : table.bloomWords = 1) (bucket : table.bucket 0 = 0) :
    table.lookup names eligible query = .ok [] := by
  simp [SymbolHash.GNU.lookup,buckets,bloom,Nat.mod_one,bucket]

theorem observe_of_reads (src : Buffer) {ps : List Program} {extent : Extent src ps}
    {words bucket : Array UInt32}
    (header : runtimeHeader src = .ok (order,h))
    (programs : readPrograms src order h = .ok ps)
    (dynamic : readDynamic src order ps = .ok rows)
    (role : selector rows 0x6ffffef5 = .ok (some address))
    (backed : mapExtent src ps address 28 = .ok extent)
    (headerWords : readWords32Order order src extent.offset 4 = .ok words)
    (bucketWord : readWords32Order order src (extent.offset+24) 1 = .ok bucket)
    (nb : words[0]! = 1) (nw : words[2]! = 1) (shift : words[3]!.toNat < 32)
    (zero : bucket[0]! = 0) : observe src = .ok [] ∧
      ∀ (table : SymbolHash.GNU) names eligible query, table.buckets = words[0]!.toNat →
        table.bloomWords = words[2]!.toNat → table.bucket 0 = bucket[0]!.toNat →
        observe src = table.lookup names eligible query := by
  have observed : observe src = .ok [] := by
    simp [observe,atAddress,header,programs,dynamic,role,backed,headerWords,bucketWord,
    nb,nw,shift,zero,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨observed, fun table names eligible query dims blooms first => ?_⟩
  exact observed.trans (empty_lookup table names eligible query (by simpa [nb] using dims)
    (by simpa [nw] using blooms) (by simpa [zero] using first)).symm

end ElfDenotation.RuntimeEmptyGNU
