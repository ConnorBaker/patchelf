import CacheIndexedObjects
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
namespace CacheObject

/-- The first phase reindexes source object tables. The ordinary subsequent path
phase keeps that indexed value, including every separately loaded object. -/
theorem SourcePlan.finish (p : SourcePlan src ws n s u) (t z : PathNameSource)
    (before : pathNameSource src = .ok (some s))
    (after : pathNameSource out = .ok (some z))
    (view : t.view = u.view) (linked : t.linked.map (·.extent) = u.linked.map (·.extent))
    (keys : objectWorldKeys t = objectWorldKeys u)
    (pathFrame : initialObjectsAt out z = initialObjectsAt (emit src ws) t) :
    initialObjects out = (initialObjects src).map (shift n) := by
  simp only [initialObjects,before,after,bind,Except.bind,pathFrame,p.result t view linked keys]

theorem shift_checker (note : Nat) (old : InitialObjectMeaning) :
    shift note old =
      (old.1.map (fun (i,v) => ((if i > note then i-1 else i),v)),
       old.2.map fun (page,roles) =>
         (page,roles.map fun (declared,actual) =>
           (declared.map (fun (i,v) => ((if i > note then i-1 else i),v)),actual))) := rfl
end CacheObject
#print axioms CacheObject.SourcePlan.finish
#print axioms CacheObject.shift_checker
