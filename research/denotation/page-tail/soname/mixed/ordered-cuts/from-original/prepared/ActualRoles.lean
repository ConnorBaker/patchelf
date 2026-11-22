import ImageVersion
import ImageRelocations
import ImageRoster
import PublicationProjection

open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI
namespace OrdinaryImage
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def roles (f : PathStrings → PathRoleValue (Option ByteArray)) (s : PathNameSource) :=
  (s.linked.map (fun r => f r.strings), s.worlds.map fun (p,rs) => (p,rs.map fun (r : PathNameRole) => f r.strings))
attribute [local irreducible] pathNameSource normalize setMeaning PathVersionNeeds.check retainChanged MappedPathSet.policies hasRequestRole
private def want (raw : ByteArray) (rs : PathStrings) :=
  (observePathRole rs).setPath 29 (some raw) raw.isEmpty

private theorem meaning (old t : PathNameSource) (raw : ByteArray)
    (symbols : t.meaning.symbols=old.meaning.symbols) (sites : roles observePathRole t=roles (want raw) old) :
    normalize t.meaning=setMeaning old.meaning raw false := by
  let f := fun r : PathRoleValue (Option ByteArray) => r.retained++r.paths
  let join := fun (v : Array (PathRoleValue (Option ByteArray)) × List (Nat × List (PathRoleValue (Option ByteArray)))) =>
    (v.1.map f,v.2.map fun (p,rs) => (p,rs.map f))
  have result := congrArg join sites
  simp only [roles,join,Array.map_map,List.map_map,Function.comp_def] at result
  unfold normalize setMeaning requestMeaning mapStrings
  congr 1
  · simpa [PathNameSource.meaning,Array.map_map,Function.comp_def,f,want] using congrArg Prod.fst result
  · simpa [PathNameSource.meaning,List.map_map,Function.comp_def,f,want] using congrArg Prod.snd result

structure Observed (src raw out : ByteArray) (s : PathNameSource) : Prop where
  paths : ∃ t, pathNameSource out=.ok (some t) ∧ normalize t.meaning=setMeaning s.meaning raw false ∧
    policies t=policies s ∧ PathVersionNeeds.check src s out t=.ok ()
  objects : ∃ v, initialObjects src=.ok v ∧ initialObjects out=.ok v
  relocations : retainRuntimeRelocations src out=.ok ()
  actual : PathOccurrences.check src s raw false out=.ok out
  mapped : check src s raw false out=.ok out

def observe (r : Moved.Image src) (raw : ByteArray) : E (PLift (Observed src raw r.clean r.before)) := do
  let s := r.before
  let ⟨plain⟩ ← demand (raw.data.contains 0=false) "counted raw operand"
  let ⟨single⟩ ← demand (PathOccurrences.multiple s=false) "multiple original occurrences"
  let ⟨oldRole⟩ ← demand (hasRequestRole s raw=true) "no original role"
  let ⟨t,seen⟩ ← r.reopen
  let ⟨syms⟩ ← demand (t.meaning.symbols=s.meaning.symbols) "projected symbol meanings"
  let ⟨names⟩ ← demand (roles observePathRole t=roles (want raw) s) "projected role paths or retained strings"
  let requested := meaning s t raw syms names
  let ⟨scalars⟩ ← demand (policies t=policies s) "projected dynamic policy"
  let ⟨v,a,b⟩ ← Moved.ImageObjects.allAt r t seen
  let ⟨rel⟩ ← ImageRelocations.retained r
  let ⟨ver⟩ ← ImageVersion.retained r t seen
  have retained : retainChanged src r.clean=.ok () := by
    unfold retainChanged
    split
    · rfl
    · simp only [rel,a,b,bind,Except.bind];simp [retainObjectValues,pure,Except.pure]
  have version : PathVersionNeeds.check src s r.clean t=.ok () := ver
  have accepted : acceptElected src s t raw false r.clean=.ok () := by
    simp [acceptElected,oldRole,requested,scalars,need,retained,version,bind,Except.bind,pure,Except.pure]
  have mark {α : Type} {x : Except String α} {y : α} (h : x=.ok y) : marked x=.ok ⟨y,h⟩ := by cases h;rfl
  have mapped : check src s raw false r.clean=.ok r.clean := by
    simp [check,checkedCandidate,oldRole,need,mark seen,mark accepted,bind,Except.bind,pure,Except.pure,Except.map]
  return ⟨⟨⟨t,seen,requested,scalars,ver⟩,⟨v,a,b⟩,rel,
    PackageRpath.Publication.occurrence_of_check plain single mapped,mapped⟩⟩
end OrdinaryImage
