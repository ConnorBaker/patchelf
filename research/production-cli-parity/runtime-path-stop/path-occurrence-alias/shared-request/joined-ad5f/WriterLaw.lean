import Law
open Patchelf.Elf
namespace Patchelf.CLI.OccurrenceComparison

private def originalGate (other : Option Nat) (old data : ByteArray) (shared : Unit → Except ε Bool)
    (k : (Nat → Bool) → Except ε α) : Except ε α := do
  let replace ← if other.isSome && data.size ≤ old.size then shared () else pure (decide (data.size > old.size))
  k fun n => replace && other == some n

private def filteredGate (other : Option Nat) (old data : ByteArray) (shared : Unit → Except ε Bool)
    (k : (Nat → Bool) → Except ε α) : Except ε α := do
  let also ← other.filterM fun _ => if old.size < data.size then pure true else shared ()
  k fun n => also == some n

private theorem gates (other : Option Nat) (old data : ByteArray) (shared : Unit → Except ε Bool)
    (k : (Nat → Bool) → Except ε α) :
    filteredGate other old data shared k = originalGate other old data shared k := by
  by_cases h : old.size < data.size
  · have h' := Nat.not_le.mpr h
    cases other <;> simp [filteredGate,originalGate,h,h',Option.filterM]
  · have h' := Nat.not_lt.mp h
    cases other <;> cases hs : shared () with
    | error e => simp [filteredGate,originalGate,h,h',hs,Option.filterM,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
    | ok yes => cases yes <;> simp [filteredGate,originalGate,h,h',hs,Option.filterM,bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

def originalWrite (opts : Options) (input : ByteArray) (e : ElfFile) (data : ByteArray) :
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

private def candidateForm (opts : Options) (input : ByteArray) (e : ElfFile) (data : ByteArray) :
    Except CliError RunResult := do
  requirePathPool input e
  withVersionPath input e fun definitions => do
    let fail := fun s => Run.badPrecondition "replace path" s
    let some rows := e.dynamic | throw (fail "missing DYNAMIC")
    let some pool := e.dynstr | throw (fail "missing string pool")
    let (some i,other) := ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat)
        Prod.snd (!opts.forceRpath) | throw (fail "missing source path")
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
    -- Upstream's choice of secondary reference is independent of whether
    -- our writer may safely reuse the source bytes (e.g. a program-only NOTE).
    filteredGate other old data (fun _ => upstreamPathShared input e pool (start + old.size)) fun changed => do
      let initialBytes := exclusive.elim pool.bytes fun (lo, hi) => rewritePathRange pool.bytes lo hi data
      let dest := initialBytes.size
      let pool := ((StringTable.mk initialBytes).appendPathBytes data).toTable
      let rows := rows.mapIdx fun n d =>
        if n == i then { tag, value := dest.toUInt64 }
        else if changed n then { d with value := dest.toUInt64 } else d
      let target := Adapter.applyOpt e e.dynamicIdx (some rows) .dynamic
      return .bytes (← (encodePathEditWith opts input e (Adapter.applyOpt target e.dynstrIdx (some pool) .strtab)).mapError fail)

private def originalForm (opts : Options) (input : ByteArray) (e : ElfFile) (data : ByteArray) :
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
    originalGate also old data (fun _ => upstreamPathShared input e pool (start + old.size)) fun changed => do
      let initialBytes := exclusive.elim pool.bytes fun (lo, hi) => rewritePathRange pool.bytes lo hi data
      let dest := initialBytes.size
      let pool := ((StringTable.mk initialBytes).appendPathBytes data).toTable
      let rows := rows.mapIdx fun n d =>
        if n == i then { tag, value := dest.toUInt64 }
        else if changed n then { d with value := dest.toUInt64 } else d
      let target := Adapter.applyOpt e e.dynamicIdx (some rows) .dynamic
      return .bytes (← (encodePathEditWith opts input e (Adapter.applyOpt target e.dynstrIdx (some pool) .strtab)).mapError fail)

private theorem original_form (o : Options) (b : ByteArray) (e : ElfFile) (p : ByteArray) :
    originalWrite o b e p = originalForm o b e p := rfl

private theorem candidate_form (o : Options) (b : ByteArray) (e : ElfFile) (p : ByteArray) :
    replaceMultiplePathsBytes o b e p = candidateForm o b e p := rfl

theorem write_exact (o : Options) (b : ByteArray) (e : ElfFile) (p : ByteArray) :
    replaceMultiplePathsBytes o b e p = originalWrite o b e p := by
  rw [candidate_form, original_form]
  unfold candidateForm originalForm
  simp only [gates,writer_selection]
  congr 1
  funext _
  congr 1
  funext ds
  cases he : e.dynamic with
  | none => rfl
  | some rows =>
    cases hp : e.dynstr with
    | none => rfl
    | some pool =>
      dsimp only
      generalize (finalTagIndex rows DynTag.runpath).orElse (fun _ => finalTagIndex rows DynTag.rpath) = choice
      cases choice <;> rfl
#print axioms write_exact
end Patchelf.CLI.OccurrenceComparison
