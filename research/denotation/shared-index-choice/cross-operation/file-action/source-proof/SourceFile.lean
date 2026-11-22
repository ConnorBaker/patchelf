import FileEntry
import BodyResult
import SparseOffers
import WordSource
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement JointIndex
namespace EnrolledFile
local instance : DecidableEq Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))
private def require (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

private def slots (code : Nat) (src : ByteArray) (opts : List Names) (f : Format) (reads : List Span) :
    (xs : List Site) → Except String {as // Aligned (Offered src opts f reads) xs as}
  | [] => return ⟨[],.nil⟩
  | s::ss => do
    let ⟨old,orig⟩ ← marked (decode f s (s.word.bytes src))
    let ⟨rest,hs⟩ ← slots code src opts f reads ss
    if same : old=action opts old then
      return ⟨(old,s.word.bytes src)::rest,.cons ⟨orig,by simp only [if_pos same]⟩ hs⟩
    else
      let codes := s.codes.filter fun i => decide (s.names i=some (action opts old).2) && permits src reads f s i
      let ⟨ne⟩ ← require (codes≠[]) "original readers offer no common licensed index"
      let ⟨yes⟩ ← require (codes.all (fun i => decide (encode f s.word.len i=encode f s.word.len code))=true) "ambiguous licensed encodings"
      return ⟨(old,encode f s.word.len code)::rest,.cons ⟨orig,by
        simp only [if_neg same]
        exact ⟨ne,fun i hi => of_decide_eq_true (List.all_eq_true.mp yes i hi)⟩⟩ hs⟩

structure Effect (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String) where
  out : ByteArray
  changed : out ≠ src
  valid : validateBytes out=.ok ()
  dependencies : ∃ owners vs, interpret src=.ok (owners,vs) ∧ interpret out=.ok (owners.map (action pairs),vs)
  objects : ∃ o, packageObjectReads src ids=.ok o ∧ packageObjectReads out ids=.ok o ∧ o.meaning out=o.meaning src
  file : ∀ (files : Array String) (opts : Options) (path : System.FilePath) (w z : Void IO.RealWorld),
    IO.FS.readBinFile path w=.ok src z → flagFile (args pairs dest files) opts path [] ids w =
      commitPrepared (args pairs dest files) opts path src (out,none) z

def fromOriginal (src : ByteArray) (pairs : List Names) (ids : List ObjectId) (dest : String)
    (fromCode toCode : UInt64) : Except String (Effect src pairs ids dest) := do
  let ⟨nonempty⟩ ← require (pairs.isEmpty=false) "no replacement"
  let ⟨enrolled⟩ ← require (ids.isEmpty=false) "no enrolled occurrence"
  let ⟨o,elect⟩ ← marked (packageObjectReads src ids)
  let ⟨pe,parsed⟩ ← marked (parse src |>.mapError parseErrorMessage)
  have parsed' : parse src=.ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨some r,requested⟩ ← marked (request src pe.elf pairs) | throw "unchanged request"
  let ⟨runtime⟩ ← require (r.hasRuntime=true) "no runtime"
  let ⟨(owners,vs),seen⟩ ← marked (interpret src)
  let ⟨optsEq⟩ ← require (r.options=pairs) "unexpected request"
  let ⟨want⟩ ← require (r.wanted=(owners.map (action r.options),vs)) "unexpected original observations"
  let ⟨(((f,sites),aux),ss),read⟩ ← marked ((requirements src.size).run src)
  let ⟨as,fields⟩ ← slots toCode.toNat src r.options f (o.frame++ss) sites
  let ws := writes sites as
  let out := emit src ws
  let ⟨lic⟩ ← require (Licensed src ws (o.frame++ss)) "assignments overlap elected reads"
  let ⟨change⟩ ← require (ws.any (fun p => decide (p.1.bytes src ≠ p.2))=true) "no changed field"
  have changed : out≠src := by
    obtain ⟨⟨s,b⟩,mem,diff⟩ := List.any_eq_true.mp change
    intro eq
    have written := emit_word lic mem
    change s.bytes out=b at written
    exact of_decide_eq_true diff (eq ▸ written)
  let wire ← NeededWord.qualify src ws fromCode toCode
  have orig : wire.before=pe := Except.ok.inj (wire.opened.symm.trans parsed')
  let ⟨again⟩ ← PackageWatch.retained src ws ids o elect
  have same := PackageWatch.meaning_eq o (ws:=ws) (src:=src) ⟨lic.1,fun s h => lic.2 s (List.mem_append_left _ h)⟩
  let ⟨(),names⟩ ← marked (commandSectionNames pe.elf)
  let ⟨ty⟩ ← require ((pe.elf.header.objType != 2 && pe.elf.header.objType != 3)=false) "unsupported type"
  let ⟨arch⟩ ← require (linuxMips32 src=false) "foreign path publication"
  let ⟨none,cache⟩ ← marked (ResolutionCache.cacheOwner src pe.elf) | throw "named cache"
  let ⟨empty⟩ ← require ((pathProgramReads src pe.elf).isEmpty=true) "retained program reads"
  let ⟨named⟩ ← require (((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type==Layout.ShType.SHT_NOBITS)=false) "NOBITS DYNAMIC"
  let parts := FileTrailer.split src pe.elf
  let ⟨body⟩ ← require (parts.body=src) "suffix"
  let hs := parts.holes.filter (FileTrailer.hasData src)
  let ⟨hsize⟩ ← require (hs.size=1) "populated holes"
  let g := hs[0]'(by omega)
  have sole : hs=#[g] := by apply Array.ext <;> simp_all [g]
  let own := FileTrailer.ownership src pe.elf
  let ⟨bound⟩ ← require (own.stop≤src.size) "owner outside file"
  let ⟨free⟩ ← require (own.ranges.any (fun z => g.start<z.stop && z.start<g.stop)=false) "owned hole"
  let ⟨order⟩ ← require (g.start≤g.stop) "reversed hole"
  let ⟨fit⟩ ← require (g.stop≤src.size) "hole outside file"
  let ⟨held⟩ ← require (Licensed src ws [⟨g.start,g.stop-g.start⟩]) "changed populated hole"
  have rest := hole src ws pe wire.after g wire.reopened (orig ▸ wire.owners) body sole bound free order fit held changed
  have dep := (offeredBytes r runtime seen want read fields lic pe.elf none).2
  have obs := dep.trans (congrArg Except.ok (want.trans (by rw [optsEq])))
  return ⟨out,changed,wire.validated,⟨owners,vs,seen,obs⟩,⟨o,elect,again,same⟩,by
    intro files opts path w z got
    have applied := (offeredBytes r runtime seen want read fields lic pe.elf opts.pageSize).1
    have act := replacement (args pairs dest files) opts src out pe wire.after r o.frame nonempty requested cache applied
      changed (Array.isEmpty_iff.mp empty) wire.reopened
    have run := actions pairs dest files opts o.frame _ _ named act
    have result := ordinary pairs dest files opts src out pe wire.after o.frame body run rest changed wire.validated
    exact issued pairs dest files opts path src out ids pe o r nonempty enrolled (input _ _ _ parsed' names ty) elect
      requested result arch runtime dep again same w z got⟩
end EnrolledFile
