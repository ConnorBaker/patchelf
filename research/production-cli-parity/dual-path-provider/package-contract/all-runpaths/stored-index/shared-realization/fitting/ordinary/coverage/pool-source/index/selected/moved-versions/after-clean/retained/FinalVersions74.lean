import CleanInput
import LiftImports
open Patchelf Elf ClassView StoredNeeded MappedPathSet PathVersionNeeds PoolSource
namespace FinalVersion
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

def roleList (f : SourceReads.File) (src : ByteArray) (v w : View) (fid : f=SourceReads.actual out)
    (as bs : List PathNameRole) :
    E (PLift (∀ ds : List (List Demand),
      (bs.zip ds).mapM (fun (r,d) => roleImports out w r d) =
      (as.zip ds).mapM (fun (r,d) => roleImports src v r d))) := do
  match as,bs with
  | [],[] => return ⟨by simp⟩
  | x::xs,y::ys =>
    let ⟨h⟩ ← perRole f src v w x y fid
    let ⟨t⟩ ← roleList f src v w fid xs ys
    return ⟨fun ds => by cases ds <;> simp [List.mapM_cons,h,t]⟩
  | _,_ => throw "different number of mapped version roles"

abbrev Worlds := List (Nat × List PathNameRole)

def worldImports (f : SourceReads.File) (src : ByteArray) (v w : View) (fid : f=SourceReads.actual out)
    (as bs : Worlds) : E (PLift (∀ ds : Meaning,
      importsAt out (⟨w,#[],#[],bs⟩ : PathNameSource) ds =
      importsAt src (⟨v,#[],#[],as⟩ : PathNameSource) ds)) := do
  match as,bs with
  | [],[] => return ⟨by simp [importsAt]⟩
  | (p,x)::xs,(q,y)::ys =>
    let ⟨eq⟩ ← I386Image.demand (p=q) "version page differs"
    let ⟨h⟩ ← roleList f src v w fid x y
    let ⟨t⟩ ← worldImports f src v w fid xs ys
    return ⟨fun (linked,ds) => by
      cases ds with
      | nil => simp [importsAt]
      | cons hd tl =>
        have tail := t (linked,tl)
        simp only [importsAt,List.zip_cons_cons,List.mapM_cons] at tail ⊢
        rw [h hd.2,tail,eq]⟩
  | _,_ => throw "different mapped version worlds"

def retained (r : Moved.Result src raw) (t : PathNameSource) :
    E (PLift (PathVersionNeeds.check src r.before r.clean t=.ok ())) := do
  let ⟨d,old⟩ ← I386Image.getRead (atSource src r.before)
  let ⟨fresh,next⟩ ← I386Image.getRead (demands r.file t)
  let ⟨same⟩ ← I386Image.demand ((d==fresh)=true) "projected version demands differ"
  have same := eq_of_beq same
  let ⟨imports,seen⟩ ← I386Image.getRead (importsAt src r.before d)
  let ⟨frame⟩ ← worldImports r.file src r.before.view t.view r.fileActual r.before.worlds t.worlds
  have req : atSource r.clean t=.ok d := by simpa only [r.fileActual,demands_actual,←same] using next
  have agreed : importsAt r.clean t d=importsAt src r.before d := frame d
  return ⟨by
    unfold PathVersionNeeds.check
    split
    · rfl
    · simp [old,req,compareReadings,agreed,seen,need,bind,Except.bind,pure,Except.pure]⟩
end FinalVersion
#print axioms FinalVersion.retained
