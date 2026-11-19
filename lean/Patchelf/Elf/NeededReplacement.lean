module

public import Patchelf.Elf.Encoder
import Std.Data.HashMap.Basic

public section

namespace Patchelf.Elf.NeededReplacement

private abbrev Names := Std.HashMap String String

/-- A shared pool for the replacement names allocated during one operation. -/
private structure OutputPool where
  table : StringTable
  added : Std.HashMap String Nat := {}
  changed : Bool := false
  invalidateCache : Bool := false

private def replaceRef (names : Names) (source : StringTable) (offset : Nat)
    (pool : OutputPool) (allowSuffix : Bool) (reuseExisting : Bool) : Except String (Nat × OutputPool) := do
  let some bytes := source.lookup offset
    | throw ("invalid string reference")
  let some old := String.fromUTF8? bytes | return (offset, pool)
  let some target := names[old]? | return (offset, pool)
  if target == old then return (offset, pool)
  let pool := {pool with changed := true, invalidateCache := pool.invalidateCache || !allowSuffix}
  if let some dest := pool.added[target]? then return (dest, pool)
  if allowSuffix && old.endsWith target then
    return (offset + bytes.size - target.toUTF8.size, pool)
  if reuseExisting then
    if let some dest := pool.table.findOffsetOf target.toUTF8 then
      return (dest, {pool with invalidateCache := true})
  let (table, dest) := pool.table.append target
  return (dest, {pool with table, added := pool.added.insert target dest, invalidateCache := true})

private def replaceVersions (names : Names) (e : ElfFile) (count dsIdx : Nat)
    (ds : StringTable) (pool : OutputPool) (reuseExisting : Bool) : Except String (ElfFile × OutputPool) := do
  if count == 0 then return (e, pool)
  let some i := e.verneedIdx | throw ("missing version needs")
  let some sec := e.sections[i]? | throw ("missing version needs")
  let link := sec.link.toNat
  let some (.strtab source) := e.contentAt (some link)
    | throw ("invalid version string table")
  let some raw := e.verneedRaw | throw ("invalid version needs")
  let shared := link == dsIdx
  let mut strings := if shared then pool else {table := source}
  let mut out := raw
  let mut pos := 0
  for _ in [:count] do
    if pos + 16 > raw.size then throw ("truncated version need")
    let old := Reader.readU32 raw (pos + 4)
    let (dest, next) ← replaceRef names (if shared then ds else source) old.toNat strings false reuseExisting
    strings := next
    if dest != old.toNat then
      if dest ≥ UInt32.size then throw ("version string offset overflow")
      out := Encoder.splice out (pos + 4) (Writer.writeU32 dest.toUInt32)
    let stride := Reader.readU32 raw (pos + 12)
    if stride == 0 then break
    pos := pos + stride.toNat
  let e := e.updateSectionContent i (.raw Layout.ShType.SHT_GNU_VERNEED (by decide) out)
  if shared then return (e, strings)
  let effects := {pool with
    changed := pool.changed || strings.changed
    invalidateCache := pool.invalidateCache || strings.invalidateCache}
  return (e.updateSectionContent link (.strtab strings.table), effects)

/-- Resolve DT_NEEDED and version-need filenames against their original, linked pools.
    A chain or cycle in the requested map is a single substitution at each occurrence. -/
def plan (e : ElfFile) (pairs : List (String × String)) (reuseExisting : Bool := false) :
    Except String (Option ElfFile × Bool) := do
  if pairs.isEmpty then return (none, false)
  let some i := e.dynamicIdx | throw ("missing dynamic section")
  let some rows := e.dynamic | throw ("missing dynamic section")
  let some dsIdx := e.dynstrIdx | throw ("missing .dynstr")
  let some ds := e.dynstr | throw ("missing .dynstr")
  let names := Std.HashMap.ofList pairs
  let mut out := rows
  let mut pool : OutputPool := {table := ds}
  let mut count := 0
  for h : k in [:rows.size] do
    let row := rows[k]
    if row.tag == .null then break
    if row.tag.encode == 0x6fffffff then count := row.value.toNat
    if row.tag == .needed then
      let (dest, next) ← replaceRef names ds row.value.toNat pool true reuseExisting
      pool := next
      out := out.set! k {row with value := dest.toUInt64}
  let (e, finalPool) ← replaceVersions names (e.updateSectionContent i (.dynamic out)) count dsIdx ds pool reuseExisting
  if !finalPool.changed then return (none, false)
  let e := e.updateSectionContent dsIdx (.strtab finalPool.table)
  return (some e, finalPool.invalidateCache)

end Patchelf.Elf.NeededReplacement
