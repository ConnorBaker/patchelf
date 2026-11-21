import Local
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd I386Image CacheRemoval CompiledDependencies
namespace CacheRetry
set_option linter.unusedSimpArgs false
structure Compacted (src name : ByteArray) where
  plan : NeededRemovalPlan src
  m : Model
  frame : m.Frame
  g : Geometry m
  rows : Array (Nat × Nat)
  active : m.v.activeRuntimeRows m.out g.ext.pos g.ext.len (some g.pages)=.ok rows
  nominal : Nominal m.v m.out rows m.move.payload
  before : m.v.dynamicStrings m.out=.ok (keptDynamicStrings [name] false plan.before)
  schedule : m.out=emit src plan.words
  remove : removeDynamicStringsBytes src [name] false=.ok m.out
  sectionCache : ∃ s, m.v.section m.out ".note.nixos.ldcache"=.ok s

def compact (src name : ByteArray) : Except String (Compacted src name) := do
  let ⟨plan,planned⟩ ← getRead (planNeededRemoval src [name] false)
  let v := plan.source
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

  let n ← CacheRetry.nominal p f w kept active
  let ⟨ns,lookup⟩ ← p.namesAt f
  let ⟨cache,got⟩ ← takeOpt (p.v.sections.find? (fun s => (StringTable.mk ns).lookup s.name ==
      some ".note.nixos.ldcache".toUTF8)) "no named original cache"
  return ⟨plan,p,f,w,kept,active,n,nominal,same,chosen,⟨cache,lookup _ cache got⟩⟩
end CacheRetry
#print axioms CacheRetry.compact
