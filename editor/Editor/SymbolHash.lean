import Editor.Header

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

/-- A positive bucket head starts exactly one contiguous run in dynsym order. -/
private def heads? (hashes : Array Nat) (first buckets : Nat) : Option (Array Nat) := do
  let mut heads := Array.replicate buckets 0
  let mut prev := buckets
  for i in [:hashes.size] do
    let key := hashes[i]! % buckets
    if key != prev then
      guard (heads[key]! == 0)
      heads := heads.set! key (first+i)
      prev := key
  return heads

/-- Keep the source table's capacity and dynsym ordinals. Test at most one bucket
    count per bit of the original count. A previously empty index stays empty. -/
def gnu (f : Header.Format) (original : ByteArray) (names : Array ByteArray) : Except String ByteArray := do
  let buckets ← f.read original 0 4
  let first ← f.read original 4 4
  let bloom ← f.read original 8 4
  let shift ← f.read original 12 4
  let base := 16 + f.width*bloom
  unless buckets > 0 && bloom > 0 && bloom &&& (bloom-1) == 0 && shift < 32 &&
      base+4*buckets ≤ original.size do throw "invalid GNU hash dimensions"
  let oldHeads ← words f original base 4 buckets
  if oldHeads.all (· == 0) then return original
  unless first > 0 && first < names.size && names.size < 2^32 &&
      base+4*(buckets+names.size-first) ≤ original.size do throw "incomplete GNU hash suffix"
  let hashes := (names.extract first names.size).map gnuHash
  let mut k := buckets
  for _ in [:buckets.log2+1] do
    if let some heads := heads? hashes first k then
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
      return raw.copySlice 0 original 0 raw.size
    k := k/2
  throw "noncontiguous GNU hash buckets"

/-- Rebucket the reachable SysV ordinals while keeping their original relative
    order within a source chain. Leave previously unindexed symbols unindexed. -/
def sysv (f : Header.Format) (original : ByteArray) (names : Array ByteArray) : Except String ByteArray := do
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
  return appendWords f (appendWords f (original.extract 0 8) 4 newHeads) 4 links

/-- A fixed point has canonical bucket heads and chains for the declared suffix, or
    has no active buckets. Extra bloom bits and inactive trailing bytes are permitted. -/
def checkGNU (f : Header.Format) (table : ByteArray) (names : Array ByteArray) : Except String Unit := do
  unless (← gnu f table names) == table do throw "GNU hash does not index these symbols"

/-- Qualify the reachable SysV ordinals. A hash table can omit dynsym rows. -/
def checkSysV (f : Header.Format) (table : ByteArray) (names : Array ByteArray) : Except String Unit := do
  unless (← sysv f table names) == table do throw "SysV hash does not index these symbols"

end Editor.SymbolHash
