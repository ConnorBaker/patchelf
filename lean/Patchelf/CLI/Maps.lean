module

public import Patchelf.CLI
import Std.Data.HashSet.Basic

public section

namespace Patchelf.CLI

open Patchelf.Elf

private abbrev Names := Std.HashMap String String

/-- A shared pool for the replacement names allocated during one operation. -/
private structure OutputPool where
  table : StringTable
  added : Std.HashMap String Nat := {}
  changed : Bool := false
  invalidateCache : Bool := false

private def replaceRef (names : Names) (source : StringTable) (offset : Nat)
    (pool : OutputPool) (allowSuffix : Bool) : Except CliError (Nat × OutputPool) := do
  let some bytes := source.lookup offset
    | throw (Run.badPrecondition "replace-needed" "invalid string reference")
  let some old := String.fromUTF8? bytes | return (offset, pool)
  let some target := names[old]? | return (offset, pool)
  if target == old then return (offset, pool)
  let pool := {pool with changed := true, invalidateCache := pool.invalidateCache || !allowSuffix}
  if let some dest := pool.added[target]? then return (dest, pool)
  if allowSuffix && old.endsWith target then
    return (offset + bytes.size - target.toUTF8.size, pool)
  let (table, dest) := pool.table.append target
  return (dest, {pool with table, added := pool.added.insert target dest, invalidateCache := true})

private def replaceVersions (names : Names) (e : ElfFile) (count dsIdx : Nat)
    (ds : StringTable) (pool : OutputPool) : Except CliError (ElfFile × OutputPool) := do
  if count == 0 then return (e, pool)
  let some i := e.verneedIdx | throw (Run.badPrecondition "replace-needed" "missing version needs")
  let some sec := e.sections[i]? | throw (Run.badPrecondition "replace-needed" "missing version needs")
  let link := sec.link.toNat
  let some (.strtab source) := e.contentAt (some link)
    | throw (Run.badPrecondition "replace-needed" "invalid version string table")
  let some raw := e.verneedRaw | throw (Run.badPrecondition "replace-needed" "invalid version needs")
  let shared := link == dsIdx
  let mut strings := if shared then pool else {table := source}
  let mut out := raw
  let mut pos := 0
  for _ in [:count] do
    if pos + 16 > raw.size then throw (Run.badPrecondition "replace-needed" "truncated version need")
    let old := Reader.readU32 raw (pos + 4)
    let (dest, next) ← replaceRef names (if shared then ds else source) old.toNat strings false
    strings := next
    if dest != old.toNat then
      if dest ≥ UInt32.size then throw (Run.badPrecondition "replace-needed" "version string offset overflow")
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
def replaceManyWithCache (opts : Options) (e : ElfFile) (pairs : List (String × String)) :
    Except CliError (RunResult × Bool) := do
  if pairs.isEmpty then return (.silent, false)
  let some i := e.dynamicIdx | throw (Run.badPrecondition "replace-needed" "missing dynamic section")
  let some rows := e.dynamic | throw (Run.badPrecondition "replace-needed" "missing dynamic section")
  let some dsIdx := e.dynstrIdx | throw (Run.badPrecondition "replace-needed" "missing .dynstr")
  let some ds := e.dynstr | throw (Run.badPrecondition "replace-needed" "missing .dynstr")
  let names := Std.HashMap.ofList pairs
  let mut out := rows
  let mut pool : OutputPool := {table := ds}
  let mut count := 0
  for h : k in [:rows.size] do
    let row := rows[k]
    if row.tag == .null then break
    if row.tag.encode == 0x6fffffff then count := row.value.toNat
    if row.tag == .needed then
      let (dest, next) ← replaceRef names ds row.value.toNat pool true
      pool := next
      out := out.set! k {row with value := dest.toUInt64}
  let (e, finalPool) ← replaceVersions names (e.updateSectionContent i (.dynamic out)) count dsIdx ds pool
  if !finalPool.changed then return (.silent, false)
  let e := e.updateSectionContent dsIdx (.strtab finalPool.table)
  return (.bytes (encodeWith opts.pageSize e), finalPool.invalidateCache)

def replaceMany (opts : Options) (e : ElfFile) (pairs : List (String × String)) :
    Except CliError RunResult :=
  Prod.fst <$> replaceManyWithCache opts e pairs

/-- Prepend the sorted set of new NEEDED occurrences together. A single layout
    preserves the old DYNAMIC at the moment the edit retires it. -/
def addNeededMany (opts : Options) (e : ElfFile) (libs : List String) :
    Except CliError RunResult := do
  if libs.isEmpty then return .silent
  let some ds := e.dynstr | throw (Run.badPrecondition "add-needed" "missing .dynstr")
  let some rows := e.dynamic | throw (Run.badPrecondition "add-needed" "missing DYNAMIC")
  let mut pool := ds
  let mut added := #[]
  for lib in libs.eraseDups.mergeSort do
    let (table, dest) := pool.append lib
    pool := table
    added := added.push ({tag := .needed, value := dest.toUInt64} : DynEntry)
  -- addNeeded reserves one further NUL after the last added library.
  let e := Adapter.applyOpt e e.dynstrIdx (some {bytes := pool.bytes.push 0}) .strtab
  let e := Adapter.applyOpt e e.dynamicIdx (some (added ++ rows)) .dynamic
  return .bytes (encodeWith opts.pageSize e)

/-- Compact the source DYNAMIC in place up to the original first terminator.
    The remaining physical slots, including that terminator, retain their bytes. -/
def compactDynamicRows (input : ByteArray) (e : ElfFile) (drop : DynEntry → Except CliError Bool) :
    Except CliError RunResult := do
  let some rows := e.dynamic | throw (Run.badPrecondition "compact DYNAMIC" "missing table")
  let some sec := e.dynamicIdx.bind (e.sections[·]?)
    | throw (Run.badPrecondition "compact DYNAMIC" "missing section")
  let mut out := input
  let mut keep := 0
  let mut count := 0
  for h : i in [:rows.size] do
    let row := rows[i]
    if row.tag == .null then break
    count := i+1
    if ← drop row then continue
    if keep != i then
      let pos := sec.offset.val + keep * 16
      out := input.copySlice (sec.offset.val + i*16) out pos 16
      if row.tag.encode == 0x70000035 then
        let value := row.value + ((i - keep) * 16).toUInt64
        out := Encoder.splice out (pos+8) (Writer.writeU64 value)
    keep := keep + 1
  if keep == count then return .silent
  let zeros : ByteArray := ⟨Array.replicate ((count - keep) * 16) 0⟩
  return .bytes (Encoder.splice out (sec.offset.val + keep * 16) zeros)

def removeNeededMany (input : ByteArray) (e : ElfFile) (libs : List String) :
    Except CliError RunResult := do
  if libs.isEmpty then return .silent
  let some ds := e.dynstr | throw (Run.badPrecondition "remove-needed" "missing .dynstr")
  let names := Std.HashSet.ofList libs
  compactDynamicRows input e fun row => do
    if row.tag != .needed then return false
    let some bytes := ds.lookup row.value.toNat | throw (Run.badPrecondition "remove-needed" "invalid NEEDED name")
    return (String.fromUTF8? bytes).any names.contains

/-- Each selected symbol updates its corresponding version word in place. -/
def clearVersionsMany (input : ByteArray) (e : ElfFile) (names : List String) :
    Except CliError RunResult := do
  if names.isEmpty then return .silent
  let some ds := e.dynstr | throw (Run.badPrecondition "clear-symbol-version" "missing .dynstr")
  let some syms := e.dynsym | throw (Run.badPrecondition "clear-symbol-version" "missing .dynsym")
  let some versions := e.versym | throw (Run.badPrecondition "clear-symbol-version" "missing .gnu.version")
  let some sec := e.versymIdx.bind (e.sections[·]?)
    | throw (Run.badPrecondition "clear-symbol-version" "missing .gnu.version")
  if syms.size != versions.size then throw (Run.badPrecondition "clear-symbol-version" "versym size mismatch")
  let selected := Std.HashSet.ofList names
  let mut out := input
  for h : i in [:syms.size] do
    let sym := syms[i]
    let some bytes := ds.lookup sym.st_name.toNat
      | throw (Run.badPrecondition "clear-symbol-version" "invalid symbol name")
    if (String.fromUTF8? bytes).any selected.contains then
      out := Encoder.splice out (sec.offset.val + i * 2) (Writer.writeU16 VER_NDX_GLOBAL)
  return .bytes out

/-- Resolve each input symbol once, then rebuild GNU and SysV lookup on the final symbol
    order and transport relocation indices through the same permutation. -/
def renameMany (opts : Options) (e : ElfFile) (pairs : List (String × String)) :
    Except CliError RunResult := do
  let some syms := e.dynsym | throw (Run.badPrecondition "rename-dynamic-symbols" "missing .dynsym")
  let some ds := e.dynstr | throw (Run.badPrecondition "rename-dynamic-symbols" "missing .dynstr")
  let names := Std.HashMap.ofList pairs
  let mut pool := ds
  let mut out := syms
  for h : k in [:syms.size] do
    let sym := syms[k]
    let some bytes := ds.lookup sym.st_name.toNat
      | throw (Run.badPrecondition "rename-dynamic-symbols" "invalid symbol name")
    let some name := String.fromUTF8? bytes | continue
    let some target := names[name]? | continue
    let (table, dest) := pool.append target
    if dest ≥ UInt32.size then throw (Run.badPrecondition "rename-dynamic-symbols" "symbol string offset overflow")
    pool := table
    out := out.set! k {sym with st_name := dest.toUInt32}
  if pool.bytes.size == ds.bytes.size then return .silent
  let e := Adapter.applyOpt e e.dynstrIdx (some pool) .strtab
  let e := Adapter.applyOpt e e.dynsymIdx (some out) .dynsym
  let tv ← (Adapter.ofElfFile e).mapError fun err =>
    Run.badPrecondition "rename-dynamic-symbols" s!"{repr err}"
  let (tv, perm) := gnuHashRebuildOp tv
  let hashes := tv.sysvHash.map fun sh =>
    match tv.dynsym with
    | none => sh
    | some syms => { table := rebuildSysVHash sh.table tv.dynstr syms.symbols }
  let e := Adapter.applyDynsym e tv.dynsym
  let e := Adapter.applyVersym e tv.versym
  let e := Adapter.applyGnuHash e tv.gnuHash
  let e := (Adapter.applySysvHash e hashes).remapRelocs perm
  return .bytes (encodeWith opts.pageSize e)

end Patchelf.CLI
