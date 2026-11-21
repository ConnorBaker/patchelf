import Names
import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd I386Image StoredNeeded CacheRemoval
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace CompiledDependencies
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def stable (src : ByteArray) (words : Words) (pool : ClassView.Section) (f : Format) : Model :=
  ⟨src,words,src.size,0,⟨0,pool,pool.file,pool.addr,pool.file.bytes src⟩,f⟩

theorem stable_out (kept : Licensed src words [pool.file]) :
    (stable src words pool f).out=emit src words := by
  let out := emit src words
  obtain ⟨bound,_⟩ := kept.2 pool.file (by simp)
  have fit : pool.file.pos+pool.file.len≤out.size := by simpa [out,emit_size] using bound
  have saved := emit_read kept (by simp : pool.file ∈ [pool.file])
  change out.extract pool.file.pos (pool.file.pos+pool.file.len)=pool.file.bytes src at saved
  have size : (pool.file.bytes src).size=pool.file.len := by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left bound]
  simp only [Model.out,stable,placed,installMoves,ByteArray.copySlice_eq_append,Id.run]
  change out.extract 0 pool.file.pos ++ (pool.file.bytes src).extract 0 (0+pool.file.len) ++
    out.extract (pool.file.pos+min pool.file.len ((pool.file.bytes src).data.size-0)) out.data.size=out
  have endAt : min pool.file.len ((pool.file.bytes src).data.size-0)=pool.file.len := by
    change min pool.file.len ((pool.file.bytes src).size-0)=_
    simp [size]
  rw [endAt,Nat.zero_add]
  have whole : (pool.file.bytes src).extract 0 pool.file.len=pool.file.bytes src := by rw [←size,ByteArray.extract_zero_size]
  rw [whole,←saved,ByteArray.extract_append_extract]
  simp only [Nat.zero_min,Nat.max_eq_right (Nat.le_add_right ..)]
  rw [ByteArray.extract_append_extract]
  change out.extract (min 0 _) (max (pool.file.pos+pool.file.len) out.size)=out
  simp [Nat.max_eq_right fit]

theorem noCacheWinner (src out : ByteArray) (alt : Unit → Except String ByteArray)
    (big : linuxMips32 src=false) (srcRead : (noRuntimeCache src.size).run src=.ok ((),oldSpans))
    (outRead : (noRuntimeCache out.size).run out=.ok ((),finalSpans)) :
    cacheRemovalPublication src out alt true=.ok out := by
  unfold cacheRemovalPublication
  simp only [big,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false]
  unfold cachePublication
  dsimp only
  by_cases h : ((src[4]? == some 1 || src[5]? == some 2) && src != out)=true <;>
    simp [h,srcRead,outRead,bind,Except.bind,pure,Except.pure]

structure Primary (src name : ByteArray) where
  plan : NeededRemovalPlan src
  planned : planNeededRemoval src [name] false=.ok plan
  selected : removeDynamicStringsBytes src [name] false=.ok (emit src plan.words)
  absent : ∃ spans, (noRuntimeCache src.size).run src=.ok ((),spans) ∧
    (noRuntimeCache (emit src plan.words).size).run (emit src plan.words)=.ok ((),spans)
  cached : cacheRemovalPublication src (emit src plan.words) (fun _ => .error "no alternative") true=.ok (emit src plan.words)

def primary (src name : ByteArray) : Except String (Primary src name) := do
  let ⟨plan,planned⟩ ← getRead (planNeededRemoval src [name] false)
  let v := plan.source
  let ⟨big⟩ ← demand (linuxMips32 src=false) "not the i386 route"
  let ⟨changed⟩ ← demand ((keptDynamicStrings [name] false plan.before == plan.before)=false) "no changed primary name"
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src dyn.file
  let raw := pool.file.bytes src
  let ⟨refs,read⟩ ← getRead (refStrings raw rows)
  let ⟨oldNames⟩ ← demand (refs=plan.before) "linked selected names"
  let kept := rows.filter (keepKey raw [name])
  let ⟨keys⟩ ← demand (enrolled kept=(enrolled rows).filter (keepKey raw [name])) "retained source indices"
  let names := (refs_removed raw [name] rows kept refs read keys).trans (congrArg (fun r => Except.ok (keptDynamicStrings [name] false r)) oldNames)
  let p := stable src plan.words pool v.format
  let ⟨owns⟩ ← demand (Licensed src plan.words [pool.file]) "primary writes touch pool"
  have same : p.out=emit src plan.words := stable_out owns
  let ⟨f⟩ ← p.enroll
  let w ← p.geometry f
  let ⟨active⟩ ← p.active f w kept
  let ⟨linked⟩ ← p.linked f w kept active
  let ⟨mapped⟩ ← p.mappedPath f w kept active
  have nominal := (linked stringRefTag).trans names
  have runtime : runtimeStrings p.v p.out=.ok (keptDynamicStrings [name] false plan.before) := by
    have one := (mapped stringRefTag).trans names
    have dedup (i : Nat) : [i,i].eraseDups=[i] := by simp [List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
    unfold View.mappedRefs at one
    simp [runtimeStrings,runtimeStringsWith,w.mapped,View.i386ProgramOrigins,w.selected,dedup,one,
      Functor.map,Except.map,bind,Except.bind,need,pure,Except.pure]
  have chosen : removeDynamicStringsBytes src [name] false=.ok p.out := by
    simp only [removeDynamicStringsBytes,List.isEmpty_cons,Bool.and_false,Bool.false_eq_true,ite_false,
      planned,bind,Except.bind,changed,←same,w.parsed,nominal,runtime]
    simp [need,bind,Except.bind,pure,Except.pure]
  let ⟨(_,spans),cache⟩ ← getRead ((noRuntimeCache src.size).run src)
  let ⟨reads⟩ ← demand (Licensed src plan.words spans) "cache trace overlaps removed rows"
  have cacheOut : (noRuntimeCache (emit src plan.words).size).run (emit src plan.words)=.ok ((),spans) := by
    rw [emit_size]; exact (noRuntimeCache src.size).replay cache (fun s h => emit_read reads h)
  return ⟨plan,planned,chosen.trans (congrArg Except.ok same),⟨spans,cache,cacheOut⟩,noCacheWinner _ _ _ big cache cacheOut⟩
end CompiledDependencies
#print axioms CompiledDependencies.primary
