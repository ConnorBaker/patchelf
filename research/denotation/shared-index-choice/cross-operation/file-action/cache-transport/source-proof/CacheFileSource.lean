import CacheEntry
import CacheNotes
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement ResolutionCache.Phases ResolutionCache.Projection EnrolledFile
namespace CacheFile
local instance : DecidableEq Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))

abbrev Relocate := ∀ {src : ByteArray} {e : ElfFile} (a : Ready src e) (ids moved : List ObjectId)
    (old : PackageObjectReads), packageObjectReads src ids=.ok old → afterSectionErasure a.n ids=.ok moved →
    Except String {now : PackageObjectReads // packageObjectReads (emit src a.x.val) moved=.ok now ∧
      now.meaning (emit src a.x.val)=old.meaning src}

def sameWindows : Relocate := fun {src _} a _ moved old _ _ => do
  let ⟨now,read⟩ ← marked (packageObjectReads (emit src a.x.val) moved)
  let ⟨coords⟩ ← needP (now.linked=old.linked ∧ now.worlds=old.worlds) "changed erased object coordinates"
  let ⟨lic⟩ ← needP (Licensed src a.x.val old.frame) "cache erasure overlaps enrolled bytes"
  have eq : now=old := by cases now; cases old; simp_all
  return ⟨now,read,eq ▸ PackageWatch.meaning_eq old lic⟩

structure Effect (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) where
  out : ByteArray
  erased : ByteArray
  removed : Nat
  moved : List ObjectId
  removal : afterSectionErasure removed ids=.ok moved
  cacheFree : ∃ v, view erased=.ok v ∧ v.runtimeCacheNotes erased=.ok []
  publishedCacheFree : ∃ v, view out=.ok v ∧ v.runtimeCacheNotes out=.ok []
  changed : out≠src
  valid : validateBytes out=.ok ()
  dependencies : ∃ owners vs, interpret src=.ok (owners,vs) ∧ interpret out=.ok (owners.map (action pairs),vs)
  objects : ∃ old now, packageObjectReads src ids=.ok old ∧ packageObjectReads erased moved=.ok now ∧
    packageObjectReads out moved=.ok now ∧ now.meaning erased=old.meaning src ∧ now.meaning out=old.meaning src
  file : ∀ (files : Array String) (opts : Options) (path : System.FilePath) (w z : Void IO.RealWorld),
    IO.FS.readBinFile path w=.ok src z → flagFile (args pairs dest files) opts path [] ids w =
      commitPrepared (args pairs dest files) opts path src (out,none) z

def qualified (moveObjects : Relocate) (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String)
    : Except String (Effect src pairs ids dest) := do
  let ⟨nonempty⟩ ← needP (pairs.isEmpty=false) "no replacement"
  let ⟨enrolled⟩ ← needP (ids.isEmpty=false) "no enrolled object"
  let ⟨old,elect⟩ ← marked (packageObjectReads src ids)
  let ⟨pe,parsed⟩ ← marked ((parse src).mapError parseErrorMessage)
  have opened : parse src=.ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨some r,req⟩ ← marked (request src pe.elf pairs) | throw "unchanged request"
  let ⟨runtime,invalidate⟩ ← needP (r.hasRuntime=true ∧ r.invalidate=true) "cache-preserving request"
  let ⟨(owners,vs),orig⟩ ← marked (interpret src)
  let ⟨want,changed⟩ ← needP (r.wanted=(owners.map (action pairs),vs) ∧ r.wanted≠(owners,vs)) "original request meaning"
  let some a := sourceReady src pe.elf | throw "no source cache erasure plan"
  let mid := emit src a.x.val
  let ⟨moved,move⟩ ← marked (afterSectionErasure a.n ids)
  let ⟨now,atMid,values⟩ ← moveObjects a ids moved old elect move
  let q ← stage mid moved now atMid r runtime
  let out := emit mid q.ws
  have diff : out≠src := by
    intro h
    have result : interpret out=.ok r.wanted := q.observed
    rw [h,orig] at result
    exact changed (Except.ok.inj result).symm
  let ⟨body⟩ ← needP ((FileTrailer.split src pe.elf).body=src) "original trailing suffix"
  let ⟨restore⟩ ← holes a q body diff
  let ⟨notes,outView,clear⟩ ← noteFrame a q
  let ⟨(),names⟩ ← marked (commandSectionNames pe.elf)
  let ⟨ty⟩ ← needP ((pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false) "unsupported ELF type"
  let ⟨arch⟩ ← needP (linuxMips32 src=false) "foreign publication"
  let ⟨first⟩ ← needP ((pathProgramReads src pe.elf).isEmpty=true) "original program payloads"
  let ⟨second⟩ ← needP ((pathProgramReads mid q.wire.before.elf).isEmpty=true) "erased program payloads"
  let ⟨named⟩ ← needP (((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type==Layout.ShType.SHT_NOBITS)=false) "NOBITS DYNAMIC"
  have obs := q.observed.trans (congrArg Except.ok want)
  have keptValues := q.same.trans values
  return ⟨out,mid,a.n,moved,move,⟨a.v,a.realize.2.1,a.realize.2.2.1⟩,⟨a.v,outView,clear⟩,diff,q.wire.validated,
    ⟨owners,vs,orig,obs⟩,⟨old,now,elect,atMid,q.fresh,values,keptValues⟩,by
    intro files opts path w z got
    let cb := rebase src ids old
    let n := NoteFrame.common (kept a.after)
    have erased := a.drop q.wire.opened (Array.isEmpty_iff.mp first)
    have edited := replacement (args pairs dest files) opts src mid out pe q.wire.before q.wire.after r
      old.frame now.frame cb moved n nonempty req invalidate a.different erased (rebased a old now move atMid values)
      (q.apply _ _) q.changed (Array.isEmpty_iff.mp second) q.wire.reopened
    have run := cacheActions pairs dest files opts old.frame _ _ cb moved named edited
    have finish := ordinary pairs dest files opts src out pe q.wire.after old.frame cb moved n body run restore diff q.wire.validated notes
    exact issued pairs dest files opts path src out ids pe old now moved r nonempty enrolled (input _ _ _ opened names ty)
      elect req finish arch runtime q.observed q.fresh keptValues w z got⟩
end CacheFile
