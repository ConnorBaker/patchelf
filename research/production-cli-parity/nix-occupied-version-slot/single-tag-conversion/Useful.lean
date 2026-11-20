import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
set_option maxHeartbeats 200000

/-- Original-reader and exclusive-window facts suffice for the actual fitted
    row-preserving computation. No target/check success is assumed. -/
theorem fitted_conversion (opts : Options) (input data old : ByteArray) (e : ElfFile)
    (rows : Array DynEntry) (pool : StringTable) (v : ValidElfFile)
    (i lo hi : Nat) (row : DynEntry) (dyn strings : Section)
    (ready : requirePathPool input e = .ok ())
    (noDef : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (hrows : e.dynamic = some rows) (hpool : e.dynstr = some pool)
    (selected : (finalTagIndex rows .runpath).or (finalTagIndex rows .rpath) = some i)
    (hrow : rows[i]? = some row) (lookup : pool.lookup row.value.toNat = some old)
    (hdyn : e.dynamicIdx.bind (e.sections[·]?) = some dyn)
    (hstrings : e.dynstrIdx.bind (e.sections[·]?) = some strings)
    (adapt : Adapter.ofElfFile e = .ok v) (different : (old == data) = false)
    (window : exclusivePathAt? input e v row none (some data) = some (lo,hi))
    (fits : data.size ≤ hi-lo) :
    replaceMultiplePathsBytes opts input e data = .ok (.bytes
      (rewritePathRange
        (if row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) then input
         else Encoder.splice input (dyn.offset.val+i*Layout.dynEntrySize)
           (Writer.writeU64 (if opts.forceRpath then DynTag.rpath else .runpath).encodeU64))
        (strings.offset.val+lo) (strings.offset.val+hi) data)) := by
  simp [replaceMultiplePathsBytes, withVersionPath, ready, noDef, hrows, hpool,
    selected, hrow, lookup, hdyn, hstrings, adapt, different, window, fits, bind, pure, Except.bind, Except.pure, Except.mapError]

/-- The changed public stage reaches that same existing writer from original
    parsed rows. This does not assert later publication/validation success. -/
theorem reached_conversion (opts : Options) (st : FlagFileState) (path : ByteArray)
    (notes : st.notes = none)
    (selected : ((st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)).any
      (fun row => row.tag != (if opts.forceRpath then DynTag.rpath else .runpath) &&
        (st.parsed.elf.dynstr.bind (·.lookup row.value.toNat)).any
          (fun old => path.size ≤ old.size)) = true) :
    flagPathResult opts st path = replaceMultiplePathsBytes opts st.bytes st.parsed.elf path := by
  simp [flagPathResult, notes, selected]

#print axioms fitted_conversion
#print axioms reached_conversion
