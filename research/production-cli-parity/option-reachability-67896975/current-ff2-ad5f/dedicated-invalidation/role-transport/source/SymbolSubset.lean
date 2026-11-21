import SymbolReader
import Publish
open Patchelf Elf ClassView StoredNeeded I386Image Fields.VersionGrowth MappedVersym
namespace CacheRemoval
set_option smartUnfolding false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
abbrev select (rs : Rows) (k : Nat) := dynamicValue rs k "versioned symbol table coordinate" "missing versioned symbol coordinate"
abbrev owners (v : View) (addr : Nat) := v.sections.zipIdx.filter (fun (s,_) => s.kind == 11 && s.addr == addr)
structure Coords where
  hash : Nat
  symbols : Nat
  stride : Nat
  vers : Nat
def aligned (c : Coords) (rs : Rows) : Prop :=
  select rs 4=.ok c.hash ∧ select rs 6=.ok c.symbols ∧ select rs 11=.ok c.stride ∧
  select rs 0x6ffffff0=.ok c.vers ∧ DirectRelocations.coord rs 17=.ok none

def coords (rs : Rows) : Except String Coords := do
  return ⟨←select rs 4,←select rs 6,←select rs 11,←select rs 0x6ffffff0⟩
def attach (s : SymbolSites) (word : Span) : SymbolSites := {s with pointer:=word}
def core (f : Format) (size : Nat) (read : Read) (sections : Array (ClassView.Section×Nat)) (entry : Nat → Nat)
    (pool : ByteArray) (c : Coords) : Except String SymbolSites := do
  let header ← read c.hash 8
  let (count,graph) ← sysvLookup f read c.hash (f.read header 0 4) (size/f.symbol.size)
  need (c.stride == f.symbol.size) "invalid runtime symbol stride"
  let mut n := max count (f.read header 4 4)
  for (s,i) in sections do
    need (s.file.within size && s.file.len%c.stride == 0 && entry i == c.stride) "invalid declared symbol extent"
    n := max n (s.file.len/c.stride)
  need (n*c.stride≤size) "invalid versioned symbol count"
  let data ← read c.symbols (n*c.stride)
  let (names,objects) ← symbolValues f size read data pool c.stride n
  need (c.vers%2==0) "unaligned runtime VERSYM"
  return ⟨graph,data,names,objects,⟨0,0⟩,c.vers,n*2⟩

private theorem okBind (x : α) (k : α → Except String β) : Except.ok x >>= k = k x := rfl
theorem core_eq (v : View) (size : Nat) (read : Read) (origin : Nat → Nat → Except String Span)
    (pages : List LoadPages) (entry : Nat → Nat) (dyn : Nat) (rs : Rows) (pool : ByteArray)
    {word : Span} (c : Coords) (h : aligned c rs)
    (idx : uniqueIndex rs (·.1 == 0x6ffffff0) "DT_VERSYM"=.ok i)
    (loc : origin (v.format.dynamic.locate .value (dyn+i*v.format.dynamic.size)).pos
      (v.format.dynamic.locate .value (dyn+i*v.format.dynamic.size)).len=.ok word) :
    symbolSites v size read origin pages entry dyn rs pool = (do let s ← core v.format size read (owners v c.symbols) entry pool c; return attach s word) := by
  obtain ⟨a,b,d,e,no⟩ := h
  have empty : relCounts v.format size pages read rs=.ok #[] := by unfold relCounts; rw [no]; rfl
  unfold symbolSites core
  simp only [select] at a b d e
  dsimp only
  simp only [a,b,d,e,empty,idx,loc,pure_bind,bind_assoc,okBind]
  rfl

end CacheRemoval
