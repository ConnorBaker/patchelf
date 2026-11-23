import Editor.Header

namespace Editor.Versions

private abbrev E := Except String
private abbrev WordRef := Bool × Nat × Nat

/-- Each GNU version record ends in a 32-bit offset to its successor. Bound its
    payload by that successor so two headers cannot claim the same operand. -/
private def chain (b : ByteArray) (start stop count width : Nat)
    (visit : Nat → Nat → E (List WordRef)) : E (List WordRef) := do
  if count == 0 || start + count * width > stop then throw "invalid version record count"
  let mut pos := start
  let mut refs := #[]
  for i in [:count] do
    if pos % 4 != 0 || pos + width > stop then throw "invalid version record extent"
    let delta ← Header.word b (pos + width - 4) 4
    let limit := if delta == 0 then stop else pos + delta
    unless (delta == 0) == (i + 1 == count) && pos + width ≤ limit && limit ≤ stop do
      throw "invalid version record link"
    refs := refs ++ (← visit pos limit).toArray
    pos := limit
  return refs.toList

/-- Decode one little-endian SHT_GNU_verneed or SHT_GNU_verdef section with
    its declared record count. Each result is (is vn_file, file offset, string index).
    The caller elects the linked pool and checks its runtime address and count. -/
def words (b : ByteArray) (pos size count : Nat) (definition : Bool) :
    Except String (List (Bool × Nat × Nat)) := do
  if pos + size > b.size then throw "version section exceeds file"
  let head := if definition then 20 else 16
  chain b pos (pos + size) count head fun base limit => do
    unless (← Header.word b base 2) == 1 do throw "unsupported version record revision"
    let n ← Header.word b (base + (if definition then 6 else 2)) 2
    let aux ← Header.word b (base + head - 8) 4
    if aux < head then throw "version auxiliary overlaps header"
    let names ← chain b (base + aux) limit n (if definition then 8 else 16) fun a _ => do
      let name := if definition then a else a + 8
      return [(false, name, ← Header.word b name 4)]
    if definition then return names
    return (true, base + 4, ← Header.word b (base + 4) 4) :: names

end Editor.Versions
