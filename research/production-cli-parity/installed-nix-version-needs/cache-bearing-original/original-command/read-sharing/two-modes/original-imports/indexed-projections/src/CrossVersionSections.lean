import ErasedVersionSections
import LinkedSlot
import StringReads
import NoteMemoryView
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open VersionSupport VersionSupport.Fitting ResolutionCache.Projection Patchelf.Research.VerdefPath
namespace CacheRoles
/-- Only the spelling actually obtained and its first NUL need survive. -/
private theorem keepName {src name : ByteArray} {ws : Words} {pool : Span} {index : Nat}
    (seen : (StringTable.mk (pool.bytes src)).lookup index = some name)
    (safe : Licensed src ws [⟨pool.pos+index,name.size+1⟩]) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup index = some name := by
  have room := (lookup_support seen).1
  have upper : index+name.size < pool.len := by
    simp only [Span.bytes,ByteArray.size_extract] at room; omega
  apply lookup_replay seen (by simpa only [Span.bytes,ByteArray.size_extract,emit_size] using room)
  intro j lo hi
  have kept := congrArg (fun b : ByteArray => b[j-index]?)
    (emit_read safe (s:=⟨pool.pos+index,name.size+1⟩) (by simp))
  simp only [Span.bytes,DormantFrame.extract_at _ _ _ _ (show j-index < pool.pos+index+(name.size+1)-(pool.pos+index) by omega)] at kept
  simpa only [Span.bytes,DormantFrame.extract_at _ _ _ _ (show j < pool.pos+pool.len-pool.pos by omega),
    show pool.pos+index+(j-index) = pool.pos+j by omega] using kept

private def nameRead (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) :
    Except String {n // (StringTable.mk (pool.bytes src)).lookup i = some n ∧
      (StringTable.mk (pool.bytes (emit src ws))).lookup i = some n} := do
  let ⟨n,found⟩ ← stored ((StringTable.mk (pool.bytes src)).lookup i)
  let ⟨ok⟩ ← requireFact (Licensed src ws [⟨pool.pos+i,n.size+1⟩]) "changed linked version spelling or NUL"
  return ⟨n,found,keepName found ok⟩

private def namesPlan (project : Project α) (src : ByteArray) (ws : Words) (f : Format)
    (extent pool : Span) : Except String (WordPlan project src ws f extent pool) := return fun w => do
  let old := StringTable.mk (pool.bytes src)
  let new := StringTable.mk (pool.bytes (emit src ws))
  let ⟨word⟩ ← requireFact (Licensed src ws [w]) "changed linked VERNEED provider index"
  let ⟨provider,read,providerRead⟩ ← nameRead src ws pool (f.read src w.pos w.len)
  let ⟨(req,trace),walk⟩ ← marked ((requirementAt f extent ⟨true,w,old,old⟩).run src)
  let ⟨safe⟩ ← requireFact (Licensed src ws trace) "changed linked version record"
  let ⟨aux⟩ ← allFacts (P := Name src f old new) (fun (s : Span) => do
    let ⟨_,seen,fresh⟩ ← nameRead src ws pool (f.read (s.bytes src) 8 4)
    return ⟨fun _ h => (seen.symm.trans h) ▸ fresh⟩) (trace.drop 2)
  have rep := (requirementAt f extent ⟨true,w,new,new⟩).replay (qrequirement old new walk aux)
    (fun _ hs => emit_read safe hs)
  return ⟨.ok (project pool (f.read src w.pos w.len) provider req),
    by dsimp only [old] at walk; simp only [projectWord,read,walk]; rfl,
    by dsimp only [old,new] at rep; simp only [projectWord,VersionSupport.scalar word f,providerRead,rep]; rfl⟩

def sectionResult (src : ByteArray) (ws : Words) (old new : View) (valid : Licensed src ws []) :
    Except String (Common (PathVersionNeeds.sections src old) (PathVersionNeeds.sections (emit src ws) new)) :=
  pairedSections demandProjection src ws old new valid (namesPlan _ _ _ _)
    "changed format" "changed linked version roots" "changed linked VERNEED chain"

def keepSourceSections (src : ByteArray) (ws : Words) (old new : View) (valid : Licensed src ws []) :
    Except String (PLift (PathVersionNeeds.sections (emit src ws) new = PathVersionNeeds.sections src old)) := do
  let ⟨_,before,after⟩ ← sectionResult src ws old new valid
  return ⟨after.trans before.symm⟩
end CacheRoles
#print axioms CacheRoles.keepSourceSections
