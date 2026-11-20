import FirstChooser
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace PlainForce

structure Plan (src text : ByteArray) (e : ElfFile) where
  v : ValidElfFile
  rows : Array DynEntry
  pool : StringTable
  i : Nat
  lo : Nat
  hi : Nat
  row : DynEntry
  prior : ByteArray
  dyn : Elf.Section
  strings : Elf.Section
  poolOK : requirePathPool src e = .ok ()
  noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false
  rowsAt : e.dynamic = some rows
  poolAt : e.dynstr = some pool
  index : (finalTagIndex rows .runpath).orElse (fun _ => finalTagIndex rows .rpath) = some i
  entry : rows[i]? = some row
  previous : pool.lookup row.value.toNat = some prior
  dy : e.dynamicIdx.bind (e.sections[·]?) = some dyn
  st : e.dynstrIdx.bind (e.sections[·]?) = some strings
  different : (prior == text) = false
  adapter : Adapter.ofElfFile e = .ok v
  bounds : exclusiveSlotAt? src e v row none (some text) = some ((lo,hi),none)
  fits : text.size ≤ hi-lo

def Plan.output (p : Plan src text e) (opts : Options) :=
  let tag := if opts.forceRpath then DynTag.rpath else .runpath
  let changed := if p.row.tag == tag then src else Encoder.splice src (p.dyn.offset.val+p.i*Layout.dynEntrySize) (Writer.writeU64 tag.encodeU64)
  rewritePathRange changed (p.strings.offset.val+p.lo) (p.strings.offset.val+p.hi) text

theorem Plan.rowsResult (p : Plan src text e) :
    replaceMultiplePathsBytes opts src e text = .ok (.bytes (p.output opts)) := by
  simp only [replaceMultiplePathsBytes,p.poolOK,bind,Except.bind,withVersionPath,p.noDefs,
    Bool.false_eq_true,↓reduceIte,p.rowsAt,p.poolAt,p.index,p.entry,p.previous,p.dy,p.st,
    p.different,Bool.false_and,p.adapter,Except.mapError,p.bounds,p.fits,pure,Except.pure,Plan.output]

theorem Plan.forced {st : FlagFileState} (p : Plan st.bytes text st.parsed.elf) (c : ResolutionCache.Phases.Conversion st.bytes text)
    (mode : opts.forceRpath = true) (note : st.notes = some frame)
    (conv : (decide (((st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)).size > 1) ||
      ((st.parsed.elf.dynamic.getD #[]).filter (·.isRpathish)).any (fun row => row.tag != DynTag.rpath &&
        (st.parsed.elf.dynstr.bind (·.lookup row.value.toNat)).any fun old => text.size ≤ old.size))=true) :
    flagPathResult opts st text = .ok (.bytes (p.output opts)) := by
  have noout : cacheFreePath? opts st.bytes text st.retained.isSome frame = none := by
    unfold cacheFreePath?; rw [mode,c.first]; rfl
  simpa only [flagPathResult,note,noout,mode,conv,↓reduceIte] using p.rowsResult (opts := opts)

end PlainForce
#print axioms PlainForce.Plan.forced
