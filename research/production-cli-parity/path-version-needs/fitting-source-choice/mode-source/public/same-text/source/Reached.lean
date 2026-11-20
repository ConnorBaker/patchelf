import Patchelf.CLI.PathRows
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OriginalModeUse
theorem rowOutcome (opts : Options) (src text : ByteArray) (e : ElfFile) (v : ValidElfFile)
    (rows : Array DynEntry) (pool : StringTable) (row : DynEntry)
    (chosen : MappedPathSet.VersionSlot src)
    (poolOK : requirePathPool src e = .ok ())
    (noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
    (rowsAt : e.dynamic = some rows) (poolAt : e.dynstr = some pool)
    (index : (finalTagIndex rows .runpath).orElse (fun _ => finalTagIndex rows .rpath) = some i)
    (entry : rows[i]? = some row) (previous : pool.lookup row.value.toNat = some old)
    (dyn : e.dynamicIdx.bind (e.sections[·]?) = some d)
    (strings : e.dynstrIdx.bind (e.sections[·]?) = some st)
    (different : (old == text && (row.tag == (if opts.forceRpath then DynTag.rpath else .runpath) || e.verneedIdx.isNone)) = false)
    (validate : Adapter.ofElfFile e = .ok v)
    (selected : exclusiveSlotAt? src e v row none (some text) = some ((lo,hi),some chosen))
    (fit : text.size ≤ hi-lo)
    (converted : chosen.convert ((if opts.forceRpath then DynTag.rpath else .runpath).encodeU64.toNat) = .ok out) :
    replaceMultiplePathsBytes opts src e text = .ok (.bytes out) := by
  unfold replaceMultiplePathsBytes
  simp only [poolOK,bind,Except.bind,withVersionPath,noDefs,Bool.false_eq_true,↓reduceIte,rowsAt,poolAt,
    index,entry,previous,dyn,strings,different,validate,Except.isOk,Except.toBool,Bool.and_false,Bool.not_true,Except.mapError,selected,fit,converted,pure,Except.pure]
#print axioms rowOutcome
end OriginalModeUse
