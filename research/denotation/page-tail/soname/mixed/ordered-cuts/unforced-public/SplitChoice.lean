import Ordinary
import Cache
open Patchelf Elf CLI ClassView MappedPathSet
namespace BareRunpath

attribute [local irreducible] pathNameSource checkedCandidate MappedPathSet.stored spellingPlan
  finishChecked PathOccurrences.repairVersion writing

theorem noRetry (single : PathOccurrences.multiple s=false) (plain : raw.data.contains 0=false)
    (unchanged : checkedCandidate src s raw false src=.error stale)
    (first : writer none=.ok before)
    (failed : finishChecked src s raw false before (some (PathOccurrences.repairVersion src s raw false))=.error bad)
    (absent : MappedPathSet.stored src s 29 raw=.error missing)
    (exhausted : spellingPlan src s raw false=.error why)
    (acquired : pathNameSource before=.ok (some placed))
    (worlds : (placed.worlds.map Prod.fst == s.worlds.map Prod.fst)=true) :
    (PathOccurrences.Evidence.registered (some s)).place src raw false none writer = .error why := by
  have zero : (0 : UInt8) ∉ raw.data := by simpa using plain
  have shorten : shortened src s raw false=.error why := by
    simp [shortened,rewriteSpelling,exhausted,bind,Except.bind]
  simp [PathOccurrences.Evidence.place,PathOccurrences.Evidence.choose,PathOccurrences.choose,
    single,zero,chooseSet,chooseChanged,unchanged,first,failed,absent,shorten,acquired,worlds,
    bind,Except.bind,Except.orElseLazy,Except.map,pure,Except.pure]

theorem splitError (whole raw : ByteArray) (d f : String) (o : Options) (pe : ParsedElf)
    (src : ByteArray) (part : (FileTrailer.split whole pe.elf).body=src)
    (mode : o.forceRpath=false) (page : o.pageSize=none)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS)=false)
    (rp : Run.dynStrings pe.elf .runpath=.ok rs) (op : Run.dynStrings pe.elf .rpath=.ok os)
    (elected : PathOccurrences.evidence src raw false=.ok (.registered (some s)))
    (desired : PathOccurrences.goal src s raw false=.ok expected)
    (changed : (normalize s.meaning != expected)=true)
    (cache : ResolutionCache.cacheOwner src pe.elf=.ok none)
    (single : PathOccurrences.multiple s=false) (plain : raw.data.contains 0=false)
    (unchanged : checkedCandidate src s raw false src=.error stale)
    (first : writing o (initial src pe) raw none=.ok before)
    (failed : finishChecked src s raw false before (some (PathOccurrences.repairVersion src s raw false))=.error bad)
    (absent : MappedPathSet.stored src s 29 raw=.error missing)
    (exhausted : spellingPlan src s raw false=.error why)
    (acquired : pathNameSource before=.ok (some placed))
    (worlds : (placed.worlds.map Prod.fst == s.worlds.map Prod.fst)=true) (v : Void IO.RealWorld) :
    ordinaryPathBody (args raw d f) o whole false pe v = .error (IO.userError why) v := by
  apply ordinaryError
  rw [part]
  apply rejectedAction _ _ _ _ _ _ named rp op
  · simpa only [mode] using elected
  · simpa only [mode] using desired
  · exact changed
  · exact cacheIdle _ cache
  · simpa only [mode,page] using noRetry single plain unchanged first failed absent exhausted acquired worlds

end BareRunpath
