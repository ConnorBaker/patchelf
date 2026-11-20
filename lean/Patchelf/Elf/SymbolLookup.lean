/-! Ordered symbol lookup from SysV and GNU ELF64 hash table getters. -/
namespace Patchelf.Elf.SymbolLookup

abbrev Name := List UInt8

def gnuHash (name : Name) : UInt32 :=
  (name.takeWhile (· != 0)).foldl (fun h c => h * 33 + c.toUInt32) 5381

def sysvStep (h : UInt32) (c : UInt8) : UInt32 :=
  let shifted := (h <<< 4) + c.toUInt32
  let high := shifted &&& 0xf0000000
  (shifted ^^^ (high >>> 24)) &&& (Complement.complement high)

def sysvHash (name : Name) : UInt32 :=
  (name.takeWhile (· != 0)).foldl sysvStep 0

/-- A finite pointer chain. Zero is the sentinel; nonzero exhaustion rejects. -/
def pointerWalk (count : Nat) (next : Nat → Nat) (accept : Nat → Bool) :
    Nat → Nat → Except String (List Nat)
  | 0, index => if index = 0 then .ok [] else .error "unterminated symbol chain"
  | fuel+1, index =>
    if index = 0 then .ok []
    else if index < count then do
      let rest ← pointerWalk count next accept fuel (next index)
      return if accept index then index::rest else rest
    else .error "symbol chain index out of bounds"

structure SysV where
  (count buckets : Nat)
  bucket : Nat → Nat
  chain : Nat → Nat

def SysV.lookup (table : SysV) (names : Nat → Name)
    (eligible : Nat → Bool) (query : Name) : Except String (List Nat) :=
  if table.buckets = 0 then .error "zero SysV bucket count"
  else pointerWalk table.count table.chain
    (fun index => names index == query && eligible index) table.count
    (table.bucket ((sysvHash query).toNat % table.buckets))

structure GNU where
  (count first buckets bloomWords shift : Nat)
  bloom : Nat → UInt64
  bucket : Nat → Nat
  chain : Nat → UInt32

-- A modulo is adequate only with the format's power-of-two bloom size check.
-- glibc uses a bitmask; the parent must certify that power-of-two header rule.
def GNU.bloomAccepts (table : GNU) (hash : UInt32) : Bool :=
  let word := table.bloom ((hash.toNat / 64) % table.bloomWords)
  let one : UInt64 := 1 <<< UInt64.ofNat (hash.toNat % 64)
  let two : UInt64 := 1 <<< UInt64.ofNat ((hash.toNat / 2^table.shift) % 64)
  word &&& (one ||| two) == one ||| two

def gnuWalk (table : GNU) (names : Nat → Name) (eligible : Nat → Bool)
    (query : Name) (hash : UInt32) : Nat → Nat → Except String (List Nat)
  | 0, _ => .error "unterminated GNU chain"
  | fuel+1, index =>
    if table.first ≤ index && index < table.count then do
      let value := table.chain index
      let rest ← if value.toNat % 2 = 1 then .ok []
        else gnuWalk table names eligible query hash fuel (index+1)
      return if value.toNat / 2 == hash.toNat / 2 && names index == query && eligible index
        then index::rest else rest
    else .error "GNU chain index out of bounds"

def GNU.lookup (table : GNU) (names : Nat → Name)
    (eligible : Nat → Bool) (query : Name) : Except String (List Nat) :=
  if table.buckets = 0 || table.bloomWords = 0 then .error "zero GNU hash dimensions"
  else
    let hash := gnuHash query
    if !table.bloomAccepts hash then .ok []
    else
      let index := table.bucket (hash.toNat % table.buckets)
      if index = 0 then .ok []
      else gnuWalk table names eligible query hash table.count index

end Patchelf.Elf.SymbolLookup
