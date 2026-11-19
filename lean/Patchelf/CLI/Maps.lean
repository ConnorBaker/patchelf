module

public import Patchelf.CLI
public import Patchelf.Elf.NeededReplacement
import Std.Data.HashSet.Basic

public section

namespace Patchelf.CLI

open Patchelf.Elf

/-- Both public command surfaces consume the same source-linked replacement plan. -/
def replaceManyWithCache (opts : Options) (e : ElfFile) (pairs : List (String × String)) :
    Except CliError (RunResult × Bool) := do
  let (target, invalidate) ← (NeededReplacement.plan e pairs).mapError (Run.badPrecondition "replace-needed")
  return (target.elim .silent (fun edited => .bytes (encodeEditWith opts.pageSize e edited)), invalidate)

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
  let before := e
  let e := Adapter.applyOpt e e.dynstrIdx (some {bytes := pool.bytes.push 0}) .strtab
  let e := Adapter.applyOpt e e.dynamicIdx (some (added ++ rows)) .dynamic
  return .bytes (encodeEditWith opts.pageSize before e)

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
  let before := e
  let e := Adapter.applyOpt e e.dynstrIdx (some pool) .strtab
  let e := Adapter.applyOpt e e.dynsymIdx (some out) .dynsym
  let tv ← (Adapter.ofElfFile e).mapError fun err =>
    Run.badPrecondition "rename-dynamic-symbols" s!"{repr err}"
  let (tv, perm) := finishRenamedSymbols tv
  let e := Adapter.applyDynsym e tv.dynsym
  let e := Adapter.applyVersym e tv.versym
  let e := Adapter.applyGnuHash e tv.gnuHash
  let e := (Adapter.applySysvHash e tv.sysvHash).remapRelocs perm
  return .bytes (encodeEditWith opts.pageSize before e)

end Patchelf.CLI
