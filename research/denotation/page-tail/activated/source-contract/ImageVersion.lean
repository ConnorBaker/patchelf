import ImportObservation
import Image
open Patchelf Elf ClassView StoredNeeded MappedPathSet PathVersionNeeds PoolSource
namespace ImageVersion
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for VersionReference.Request, VersionReference.Binding, Import

def demands (b : SourceReads.File) (s : PathNameSource) : E Meaning := do
  let linked ← MovedVersions.sections (fun _ _ provider req => demand provider (unindexed req)) b s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM fun r => do
      let es ← MovedVersions.entries s.view b r.layers r.rows r.pool
      return es.map fun e => demand e.provider e.requirement)
  return (linked,worlds)

theorem demands_actual (bs s) : demands (SourceReads.actual bs) s = atSource bs s := by
  unfold demands atSource PathVersionNeeds.sections
  simp only [MovedVersions.sections,PathVersionNeeds.sectionsWith,MovedVersions.vers_actual,
    MovedVersions.req_actual,MovedVersions.trueWord]
  rfl

/-- Compute the product's version verdict from its original and sparse projected
readers. Distinct physical encodings may denote the same relocated import. -/
def verdict (r : Moved.Image src) (t : PathNameSource) (seen : pathNameSource r.clean=.ok (some t)) :
    E {result : E Unit // PathVersionNeeds.check src r.before r.clean t=result} := do
  let ⟨d,old⟩ ← I386Image.getRead (atSource src r.before)
  let ⟨e,projected⟩ ← I386Image.getRead (demands r.file t)
  let ⟨a,originalImports⟩ ← I386Image.getRead (importsAt src r.before d)
  let ⟨b,imports⟩ ← I386Image.getRead (SourceImport.observed r.file t e)
  have fresh : atSource r.clean t=.ok e := by simpa only [r.fileActual,demands_actual] using projected
  have targetImports : importsAt r.clean t e=.ok b := by simpa only [r.fileActual,SourceImport.observed_actual] using imports
  return ⟨(do
    need (d==e) "retained version requirements changed"
    need (a==b) "retained relocated import binding changed"),by
    unfold PathVersionNeeds.check
    split
    · rename_i same
      have bytes : r.clean=src := eq_of_beq same
      rw [bytes,r.original] at seen
      have eq : r.before=t := Option.some.inj (Except.ok.inj seen)
      rw [bytes,←eq,old] at fresh
      rw [bytes,←eq,←Except.ok.inj fresh,originalImports] at targetImports
      rw [←Except.ok.inj fresh,←Except.ok.inj targetImports]
      simp [need]
    · simp [compareReadings,old,fresh,originalImports,targetImports,bind,Except.bind,pure,Except.pure]⟩

def retained (r : Moved.Image src) (t : PathNameSource) (seen : pathNameSource r.clean=.ok (some t)) :
    E (PLift (PathVersionNeeds.check src r.before r.clean t=.ok ())) := do
  let ⟨result,agrees⟩ ← verdict r t seen
  let ⟨(),done⟩ ← I386Image.getRead result
  return ⟨agrees.trans done⟩
end ImageVersion
