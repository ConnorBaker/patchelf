module

public import Patchelf.Elf.MappedVersym

@[expose] public section
namespace Patchelf.Elf.VersionReference
open ClassView StoredNeeded

/-- Source-derived VERNEED record. Index/placement is not a requested lookup argument. -/
abbrev Requirement := ByteArray × List Auxiliary
structure Request where
  provider : ByteArray
  names : Names
  hash : Nat
  hidden : Bool
  deriving BEq

/-- glibc fills l_versions in chain order; a later auxiliary at the same masked
    slot overwrites the earlier one. Startup flags remain independently observed by MappedRequirements.meaning. -/
def slots (requirements : List Requirement) (pairs : List Names) : List (Nat × Request) :=
  requirements.flatMap fun (provider,aux) => aux.map fun (hash,_,other,names) =>
    (other &&& 0x7fff, ⟨StoredNeeded.rename pairs provider,names,hash,other &&& 0x8000 != 0⟩)

def request (requirements : List Requirement) (pairs : List Names) (raw : Nat) : Option Request :=
  (slots requirements pairs).reverse.lookup (raw &&& 0x7fff)

inductive Binding where
  | exact (raw : Nat) (selected : Option Request)
  | imported (selected : Request)
  deriving BEq

def ordinary (f : Format) (symbols : ByteArray) (ordinal raw : Nat) (allow : Bool) :=
  let info := f.read symbols (ordinal*16+12) 1
  allow && raw &&& 0x7fff > 1 && (info / 16 == 1 || info / 16 == 2) &&
    f.read symbols (ordinal*16+13) 1 % 4 == 0 && f.read symbols (ordinal*16+14) 2 == 0

/-- Only ordinary undefined GLOBAL/WEAK references are quotiented. Special
    0/1, defined, non-default visibility, absent/zero-hash slots retain raw bits.
    The import's VERSYM high bit is masked by both i386 relocation consumers;
    request.hidden comes from vna_other, a different field. -/
def selectedBinding (f : Format) (symbols : ByteArray) (ordinal raw : Nat) (allow : Bool)
    (selected : Option Request) : Binding :=
  match selected with
  | some r => if ordinary f symbols ordinal raw allow && r.hash != 0 then .imported r else .exact raw selected
  | none => .exact raw none

def binding (f : Format) (requirements : List Requirement) (pairs : List Names)
    (symbols : ByteArray) (ordinal raw : Nat) (allow : Bool) :=
  selectedBinding f symbols ordinal raw allow (request requirements pairs raw)

/-- Resolve the role's halfwords against one original, last-mapping-first slot table. -/
def bindings (f : Format) (requirements : List Requirement) (pairs : List Names)
    (allow : Bool) (t : MappedVersym.Table) : List Binding :=
  let byIndex := (slots requirements pairs).reverse
  (List.range (t.indices.size/2)).map fun i =>
    let raw := f.read t.indices (i*2) 2
    selectedBinding f t.symbols i raw allow (byIndex.lookup (raw &&& 0x7fff))

/-- The quotient has a concrete lookup witness; equal spelling alone is insufficient. -/
theorem imported_has_slot (f : Format) (requirements : List Requirement) (pairs : List Names)
    (symbols : ByteArray) (ordinal raw : Nat) (allow : Bool) (r : Request)
    (h : binding f requirements pairs symbols ordinal raw allow = .imported r) :
    request requirements pairs raw = some r ∧ r.hash != 0 := by
  unfold binding selectedBinding at h
  split at h
  · split at h
    · cases h
      exact ⟨by assumption, by simp_all⟩
    · contradiction
  · contradiction

/-- A selected nonzero request fully determines an admitted import's version argument. -/
theorem binding_imported (f : Format) (reqs : List Requirement) (pairs : List Names)
    (symbols : ByteArray) (i raw : Nat) (allow : Bool) (r : Request)
    (selected : request reqs pairs raw = some r)
    (eligible : ordinary f symbols i raw allow = true) (nonzero : r.hash != 0) :
    binding f reqs pairs symbols i raw allow = .imported r := by
  simp [binding, selectedBinding, selected, eligible, nonzero]

end Patchelf.Elf.VersionReference
