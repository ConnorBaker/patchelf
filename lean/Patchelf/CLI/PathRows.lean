module

public import Patchelf.CLI.PathSharing

public section

namespace Patchelf.CLI

open Patchelf.Elf

def finalTagIndex (rows : Array DynEntry) (tag : DynTag) : Option Nat :=
  rows.toList.zipIdx.reverse.findSome? fun (r, i) => if r.tag == tag then some i else none

/-- Update one elected row or prepend a missing row. Every other occurrence
keeps its position and value, including repeated path tags. -/
def putDynamicRow (opts : Options) (input : ByteArray) (e : ElfFile) (idx : Option Nat)
    (row : DynEntry) (pool : Option StringTable := none) : Except CliError RunResult := do
  let some rows := e.dynamic | throw (Run.badPrecondition "update DYNAMIC" "missing table")
  let some dyn := e.dynamicIdx.bind (e.sections[·]?) | throw (Run.badPrecondition "update DYNAMIC" "missing section")
  if let some i := idx then
    if pool.isNone then
      return .bytes (Encoder.splice input (dyn.offset.val + i * Layout.dynEntrySize) row.write)
  let outRows := idx.elim (#[row] ++ rows) fun i => rows.set! i row
  let target := Adapter.applyOpt e e.dynamicIdx (some outRows) .dynamic
  return .bytes (encodeEditWith opts.pageSize e (Adapter.applyOpt target e.dynstrIdx pool .strtab))

/-- Multiple RPATH/RUNPATH occurrences retain their positions. Upstream's
conversion elects the last RUNPATH if present. A growing replacement can also
update the last RPATH. A short exclusive overwrite preserves its previous
meaning when it refers to a different string. -/
def replaceMultiplePathsBytes (opts : Options) (input : ByteArray) (e : ElfFile) (data : ByteArray) :
    Except CliError RunResult := do
  requirePathPool input e
  withVersionPath input e fun definitions => do
    let fail := fun s => Run.badPrecondition "replace path" s
    let some rows := e.dynamic | throw (fail "missing DYNAMIC")
    let some pool := e.dynstr | throw (fail "missing string pool")
    let rp := finalTagIndex rows .rpath
    let run := finalTagIndex rows .runpath
    let some i := run.orElse fun _ => rp | throw (fail "missing source path")
    let some src := rows[i]? | throw (fail "missing source path")
    let some old := pool.lookup src.value.toNat | throw (fail "invalid source path")
    let tag := if opts.forceRpath then DynTag.rpath else .runpath
    let start := src.value.toNat
    let some dyn := e.dynamicIdx.bind (e.sections[·]?) | throw (fail "missing DYNAMIC")
    let some strings := e.dynstrIdx.bind (e.sections[·]?) | throw (fail "missing string pool")
    let converted := if src.tag == tag then input else
      Encoder.splice input (dyn.offset.val + i * Layout.dynEntrySize) (Writer.writeU64 tag.encodeU64)
    if old == data && (src.tag == tag || e.verneedIdx.isNone) then return .bytes converted
    let validated := Adapter.ofElfFile e
    if old == data && !validated.isOk then return .bytes converted
    let v ← validated.mapError fun err => fail (reprStr err)
    let selected := exclusiveSlotAt? input e v src definitions (some data)
    if let some ((lo,hi),proof) := selected then
      if data.size ≤ hi-lo then
        if let some slot := proof then
          if let .ok bytes := slot.convert tag.encodeU64.toNat then return .bytes bytes
        else return .bytes (rewritePathRange converted (strings.offset.val+lo) (strings.offset.val+hi) data)
    if old == data then return .bytes converted
    let exclusive := Prod.fst <$> selected
    let also := if !opts.forceRpath && run.isSome then rp else none
    -- Upstream's choice of secondary reference is independent of whether
    -- our writer may safely reuse the source bytes (e.g. a program-only NOTE).
    let replaceOther ← if also.isSome && data.size ≤ old.size then
      upstreamPathShared input e pool (start + old.size)
    else pure (decide (data.size > old.size))
    let initialBytes := exclusive.elim pool.bytes fun (lo, hi) => rewritePathRange pool.bytes lo hi data
    let dest := initialBytes.size
    let pool := ((StringTable.mk initialBytes).appendPathBytes data).toTable
    let rows := rows.mapIdx fun n d =>
      if n == i then { tag, value := dest.toUInt64 }
      else if replaceOther && also == some n then { d with value := dest.toUInt64 } else d
    let target := Adapter.applyOpt e e.dynamicIdx (some rows) .dynamic
    return .bytes (← (encodePathEditWith opts input e (Adapter.applyOpt target e.dynstrIdx (some pool) .strtab)).mapError fail)

def replaceMultiplePaths (opts : Options) (input : ByteArray) (e : ElfFile) (path : String) :
    Except CliError RunResult :=
  replaceMultiplePathsBytes opts input e path.toUTF8

end Patchelf.CLI
