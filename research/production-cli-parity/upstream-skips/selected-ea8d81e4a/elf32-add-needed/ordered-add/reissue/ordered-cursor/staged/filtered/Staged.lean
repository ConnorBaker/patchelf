import Roster
import EditWord
import GuardFrame
open Patchelf Elf ClassView CLI OrderedAdd StoredNeeded I386Image
namespace CompiledDependencies
set_option smartUnfolding false
set_option linter.unusedSimpArgs false

structure Published (src name : ByteArray) where
  out : ByteArray
  q : Span
  before : List (List ByteArray)
  source : dependencyCursor src=some q
  original : dependencyReadings src q=.ok before
  reading : dependencyReadings out q=.ok (before.map (edit name).apply)
  written : ∀ dest dbg path io next, IO.FS.readBinFile path io=.ok src next →
    flagFile (args name dest) (options dest dbg) path io=writeOutput ⟨dest⟩ out next

def original (src name : ByteArray) : Except String (Published src name) := do
  let one ← primary src name
  let srcView := one.plan.source
  let ws := one.plan.words
  let mid := emit src ws
  let ⟨arch⟩ ← demand ((src[4]? == some 1)=true ∧ linuxMips32 src=false) "ordinary foreign i386"
  let ⟨cursor,enrolled⟩ ← takeOpt (dependencyCursor src) "no retained source cursor"
  let ⟨ls,sourcePages⟩ ← takeOpt (srcView.i386Pages src) "source pages"
  let ⟨fixed,oldRows⟩ ← getRead (srcView.activeRuntimeRows src cursor.pos cursor.len (some ls))
  let ⟨before,sourceNames⟩ ← getRead (mappedNames src ls fixed)
  let dyn ← srcView.section src ".dynamic"
  let pool ← srcView.section src ".dynstr"
  let active ← srcView.format.rows src dyn.file
  let kept := active.filter (CacheRemoval.keepKey (pool.file.bytes src) [name])
  let o ← projected src [] pool srcView.format cursor active fixed
  let oldRead := o.readings
  have read : dependencyReadings src cursor=.ok oldRead := o.actual
  let m ← projected src ws pool srcView.format cursor kept fixed
  let ⟨stale⟩ ← demand (m.readings≠oldRead.map (edit name).apply) "preferred already realizes all names"
  let ⟨same⟩ ← demand (before=m.names) "source dependency spellings change"
  let ⟨total⟩ ← demand (∀ r ∈ fixed, r.1=1 → (before.lookup r.2).isSome=true) "dependency index unresolved"
  let stride := m.v.format.dynamic.size
  let ⟨span,orig⟩ ← getRead (m.v.runtimeOrigin (some m.layers) src cursor.pos ((fixed.size+1)*stride))
  have whereAt : m.v.runtimeOrigin (some m.layers) mid cursor.pos ((fixed.size+1)*stride)=.ok span := by
    simpa only [View.runtimeOrigin,mid,emit_size] using orig
  let ⟨ns,atNs⟩ ← takeOpt (m.v.sections[m.v.names]?) "missing section name table"
  let ⟨keepNames⟩ ← demand (Licensed src ws [ns.file]) "section names overlap"
  let ⟨d,selected⟩ ← getRead (m.v.section src ".dynamic")
  have sectionAt : m.v.section mid ".dynamic"=.ok d := by
    simpa only [View.section,atNs,mid,emit_read keepNames (by simp : ns.file ∈ [ns.file])] using selected
  let ⟨extra,hx⟩ ← getRead (DynamicRows.assignments src m.v.format ⟨span,fixed⟩ (keepCursor name before))
  let slots := (List.range (fixed.size+1)).map fun i => Span.mk (span.pos+i*stride) stride
  let ⟨preserve⟩ ← demand (Licensed src ws (slots++extra.map Prod.fst)) "cursor record affected"
  have wAt : ∀ i ≤ fixed.size, (Span.mk (span.pos+i*stride) stride).bytes mid = (Span.mk (span.pos+i*stride) stride).bytes src := by
    intro i hi
    apply emit_read preserve
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have assign := (rows_eq src mid m.v.format ⟨span,fixed⟩ (keepCursor name before) wAt).trans hx
  let reads := d.file::m.v.compactionReads d
  let ⟨license⟩ ← demand (Licensed src extra reads) "cursor conflicts with protected source bytes"
  have right := licenseAfter src ws extra reads license (fun w hw => emit_read preserve (List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩)))
  let keptFixed := fixed.filter fun r => if r.1==1 then (before.lookup r.2).any (· != name) else true
  let z ← projected src (extra++ws) pool srcView.format cursor kept keptFixed
  let ⟨ok⟩ ← roster src name (pool.file.bytes src) o z
  have eq : emit src (extra++ws)=emit mid extra := by simp only [emit,List.foldr_append,mid]
  have final := (eq ▸ z.actual).trans (congrArg Except.ok ok)
  let ⟨guards⟩ ← DependencyGuard.wordGuards src ws extra pool srcView.format kept
  return ⟨emit mid extra,cursor,oldRead,enrolled,read,final,by
    obtain ⟨meaning,choice⟩ := cursor_after src mid name m.v srcView m.layers ls cursor span fixed before oldRead m.readings d extra
      enrolled read m.actual stale m.parsed m.mapped one.plan.selected sourcePages oldRows m.fixed sourceNames
      (m.spelled.trans (congrArg Except.ok same.symm)) total whereAt assign sectionAt right final
    intro dest dbg path io next input
    exact reached src mid mid name dest dbg path ⟨_,meaning⟩ io next input arch.1 arch.2 one.selected one.cached (guards.checked choice)⟩
end CompiledDependencies
#print axioms CompiledDependencies.original
