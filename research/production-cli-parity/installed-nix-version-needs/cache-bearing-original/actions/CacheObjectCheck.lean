import CacheOutput
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open MappedPathSet
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem FullOutput.object_check (q : FullOutput src text pe dest files)
    (original : parse src = .ok pe) (live : q.b.rt = some rt) (old : InitialObjectMeaning) :
    let current : InitialObjectMeaning :=
      (old.1.map (fun (i,v) => ((if i > q.b.n then i-1 else i),v)),
       old.2.map fun (page,roles) =>
         (page,roles.map fun (declared,actual) =>
           (declared.map (fun (i,v) => ((if i > q.b.n then i-1 else i),v)),actual)))
    retainObjectValues src (emit (emit src q.b.x.val) q.a.f.plan.words) old current = .ok () := by
  have er := erase src pe.elf q.b.owner q.b.nonzero q.b.geometryRead q.b.words q.b.enough
    q.b.valid q.b.source q.b.beforeRead q.b.model q.b.groups q.b.count q.b.clear (aligned_of_all q.b.agree)
  have keep := (commonNotes q.b.realize.2.1 q.b.realize.2.2.2).1
  have check := (commonNotes q.noteWords.values.1 (q.noteWords.values.2.1.trans q.b.realize.2.2.2)).2
  have empty := q.noteWords.values.2.2.trans q.b.realize.2.2.1
  have sht := emit_read q.shtFrame (s:=q.b.v.sht) (by simp)
  dsimp only
  unfold retainObjectValues
  simp [original,q.b.owner,live,er,q.b.realize.2.1,q.noteWords.values.1,keep,check,empty,sht,
      need,bind,Except.bind,pure,Except.pure]
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.FullOutput.object_check
