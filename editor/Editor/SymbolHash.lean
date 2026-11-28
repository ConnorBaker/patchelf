import Editor.Header
import Std.Data.HashMap

namespace Editor.SymbolHash

/-- ELF hash functions on the contents of an original or requested C string. -/
def gnuHash (name : ByteArray) : Nat :=
  (name.foldl (fun (h : UInt32) c => h * 33 + c.toUInt32) 5381).toNat

def sysvHash (name : ByteArray) : Nat :=
  (name.foldl (fun (h : UInt32) c =>
    let n := (h <<< 4) + c.toUInt32
    let top := n &&& 0xf0000000
    (n ^^^ (top >>> 24)) &&& (~~~top)) 0).toNat

private def words (f : Header.Format) (b : ByteArray) (off width count : Nat) :=
  (Array.range count).mapM fun i => f.read b (off + i * width) width

private def appendWords (f : Header.Format) (b : ByteArray) (width : Nat) (values : Array Nat) :=
  values.foldl (fun raw n => raw ++ f.encode n width) b

/-- Each readable bucket occupies one run. A writer also orders the runs by bucket. -/
private def heads? (ordered : Bool) (hashes : Array Nat) (first buckets : Nat) : Option (Array Nat) := do
  let mut heads := Array.replicate buckets 0
  let mut prev := buckets
  for i in [:hashes.size] do
    let key := hashes[i]! % buckets
    if key != prev then
      guard (if ordered then prev == buckets || prev < key else heads[key]! == 0)
      heads := heads.set! key (first+i)
      prev := key
  return heads

/-- Keep the source table's capacity and dynsym ordinals. Test at most one bucket
    count per bit of the original count. A previously empty index stays empty. -/
private def gnuTable (ordered : Bool) (f : Header.Format) (original : ByteArray) (names : Array ByteArray) :
    Except String (ByteArray × Option Nat) := do
  let buckets ← f.read original 0 4
  let first ← f.read original 4 4
  let bloom ← f.read original 8 4
  let shift ← f.read original 12 4
  let base := 16 + f.width*bloom
  unless buckets > 0 && bloom > 0 && bloom &&& (bloom-1) == 0 && shift < 32 &&
      base+4*buckets ≤ original.size do throw "invalid GNU hash dimensions"
  let oldHeads ← words f original base 4 buckets
  if oldHeads.all (· == 0) then return (original, none)
  unless first > 0 && first < names.size && names.size < 2^32 &&
      base+4*(buckets+names.size-first) ≤ original.size do throw "incomplete GNU hash suffix"
  let hashes := (names.extract first names.size).map gnuHash
  let mut k := buckets
  for _ in [:buckets.log2+1] do
    if let some heads := heads? ordered hashes first k then
      let mut bits ← words f original 16 f.width bloom
      let nbits := 8*f.width
      let mut chains := #[]
      for i in [:hashes.size] do
        let h := hashes[i]!
        let slot := (h/nbits)%bloom
        let mask := (1 <<< (h%nbits)) ||| (1 <<< ((h >>> shift)%nbits))
        bits := bits.modify slot (· ||| mask)
        let last := (hashes[i+1]?.map (· % k)) != some (h % k)
        chains := chains.push (h/2*2 + last.toNat)
      let header := f.encode k 4 ++ original.extract 4 16
      let raw := appendWords f (appendWords f (appendWords f header f.width bits) 4 heads) 4 chains
      return (raw.copySlice 0 original 0 raw.size, some first)
    k := k/2
  throw "noncontiguous GNU hash buckets"

/-- Rebucket the reachable SysV ordinals while keeping their original relative
    order within a source chain. Leave previously unindexed symbols unindexed. -/
private def sysvTable (f : Header.Format) (original : ByteArray) (names : Array ByteArray) :
    Except String (ByteArray × Array Nat) := do
  let buckets ← f.read original 0 4
  let count ← f.read original 4 4
  unless buckets > 0 && count == names.size && count > 0 &&
      8+4*(buckets+count) == original.size do throw "invalid SysV hash dimensions"
  let heads ← words f original 8 4 buckets
  let mut links ← words f original (8+4*buckets) 4 count
  let mut seen := Array.replicate count false
  let mut order := #[]
  for head in heads do
    let mut i := head
    while i != 0 do
      unless seen[i]? == some false do throw "invalid SysV hash chain"
      seen := seen.set! i true
      order := order.push i
      i := links[i]!
  let mut newHeads := Array.replicate buckets 0
  for i in order.reverse do
    let key := sysvHash names[i]! % buckets
    links := links.set! i newHeads[key]!
    newHeads := newHeads.set! key i
  return (appendWords f (appendWords f (original.extract 0 8) 4 newHeads) 4 links, order)

def gnu (f : Header.Format) (table : ByteArray) (names : Array ByteArray) : Except String ByteArray :=
  Prod.fst <$> gnuTable true f table names

def sysv (f : Header.Format) (table : ByteArray) (names : Array ByteArray) : Except String ByteArray :=
  Prod.fst <$> sysvTable f table names

/-- GNU visits matching names in suffix ordinal order. SysV chains can omit ordinals
    and visit two same-name definitions in either order. -/
inductive Index
  | gnu (first : Option Nat)
  | sysv (ranks : Array (Option Nat))
  deriving BEq, DecidableEq, Repr

/-- Read lookup candidates from the wire. The fixed-point check admits extra GNU
    bloom bits and inactive bytes while authenticating bucket and chain assignments. -/
def observe (f : Header.Format) (isGNU : Bool) (table : ByteArray) (names : Array ByteArray) :
    Except String Index := do
  if isGNU then
    let (built, first) ← gnuTable false f table names
    unless built == table do throw "GNU hash does not index these symbols"
    return .gnu first
  let (built, order) ← sysvTable f table names
  unless built == table do throw "SysV hash does not index these symbols"
  let mut counts : Std.HashMap ByteArray Nat := ∅
  let mut ranks := Array.replicate names.size none
  for i in order do
    let name := names[i]!
    let rank := counts.getD name 0
    ranks := ranks.set! i (some rank)
    counts := counts.insert name (rank+1)
  return .sysv ranks

end Editor.SymbolHash
