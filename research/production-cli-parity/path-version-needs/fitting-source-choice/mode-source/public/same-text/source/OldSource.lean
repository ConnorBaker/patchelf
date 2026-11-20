import Joined
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalComparison
open OriginalModeUse
structure Source (opts : Options) (src text : ByteArray) (e : ElfFile) where
  v : ValidElfFile
  rows : Array DynEntry
  pool : StringTable
  row : DynEntry
  i : Nat
  lo : Nat
  hi : Nat
  old : ByteArray
  d : Elf.Section
  st : Elf.Section
  slot : MappedPathSet.VersionSlot src
  words : StoredNeeded.Words
  reads : List Span
  poolOK : requirePathPool src e = .ok ()
  noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false
  rowsAt : e.dynamic = some rows
  poolAt : e.dynstr = some pool
  index : (finalTagIndex rows .runpath).orElse (fun _ => finalTagIndex rows .rpath) = some i
  entry : rows[i]? = some row
  previous : pool.lookup row.value.toNat = some old
  dyn : e.dynamicIdx.bind (e.sections[·]?) = some d
  strings : e.dynstrIdx.bind (e.sections[·]?) = some st
  different : (old == text && (row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) || e.verneedIdx.isNone)) = false
  validate : Adapter.ofElfFile e = .ok v
  selected : exclusiveSlotAt? src e v row none (some text) = some ((lo,hi),some slot)
  fit : text.size ≤ hi-lo
  poolIdx : Nat
  was : ByteArray
  poolIndex : e.dynstrIdx = some poolIdx
  stAt : e.sections[poolIdx]? = some st
  originalName : v.dynstr.toTable.lookup row.value.toNat = some was
  schedule : oldPlan src ⟨st.offset.val,st.encodedSize⟩ slot ((if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat) = .ok (words,reads)
  license : StoredNeeded.Licensed src words reads

theorem fromOriginal (s : Source opts src text e) :
    let out := StoredNeeded.emit src s.words
    replaceMultiplePathsBytes opts src e text = .ok (.bytes out) ∧
    (∀ p ∈ s.words, p.1.bytes out = p.2) ∧ (∀ r ∈ s.reads, r.bytes out = r.bytes src) := by
  refine ⟨rowOutcome opts src text e s.v s.rows s.pool s.row s.slot s.poolOK s.noDefs s.rowsAt
    s.poolAt s.index s.entry s.previous s.dyn s.strings s.different s.validate s.selected s.fit ?_,?_,?_⟩
  · rw [selectedConverter src text e s.v s.row s.st s.was s.poolIdx s.poolIndex s.stAt s.originalName s.selected]
    simp [s.schedule,DynamicRows.write_useful s.license,Bind.bind,Except.bind]
  · rintro ⟨sp,bytes⟩ mem
    exact StoredNeeded.emit_word s.license mem
  · exact fun _ mem => StoredNeeded.emit_read s.license mem
#print axioms fromOriginal
end OriginalComparison
