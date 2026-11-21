import PhysicalSource
import FixedModel
open Patchelf Elf ClassView StoredNeeded I386Image CacheRemoval
namespace CacheRetry
set_option smartUnfolding false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem mapSame (xs : List α) (f g : α→Except String β) (h : ∀ x∈xs,f x=g x) :
    xs.mapM f=xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
def certifiedMap (xs : List α) (f : α→Except String β)
    (project : ∀ x, Except String {b // f x=.ok b}) :
    Except String {ys // xs.mapM f=.ok ys} := do
  match xs with
  | [] => return ⟨[],rfl⟩
  | x::xs =>
    let ⟨y,a⟩ ← project x
    let ⟨ys,b⟩ ← certifiedMap xs f project
    return ⟨y::ys,by rw [List.mapM_cons,a,b]; rfl⟩

abbrev localRead (v : View) (src : ByteArray) (ls : List LoadPages) (o : Nat) : Except String RetainedNotes := do
  let table : Span := ⟨o,v.pht.len⟩
  need (table.within src.size) "elected runtime program table outside file"
  let row := fun i => v.format.field src v.format.program (o+i*v.format.program.size)
  let areas ← noteAreasIn v src.size row [ls]
  return (← areas.mapM (·.meanings v.format src)).filter (!·.isEmpty)

def perOrigin (src : ByteArray) (ws : Words) (f : Format) (g : (model src ws f).Frame)
    (ls : List LoadPages) (o : Nat) :
    Except String {groups // localRead (model src ws f).v (model src ws f).out ls o=.ok groups} := do
  let m:=model src ws f
  let ⟨origin⟩ ← demand (o=m.v.pht.pos) "requires same physical PHT origin"
  let ⟨bound⟩ ← demand ((Span.mk o m.v.pht.len).within src.size=true) "PHT exceeds file size"
  let ⟨areas,selected⟩ ← getRead (noteAreasIn m.v src.size m.ph [ls])
  let ⟨license⟩ ← demand (Licensed src ws (areas.map (·.area))) "NOTE payload touches changed bytes"
  let ⟨groups,read⟩ ← getRead (areas.mapM (·.meanings f src))
  have length : m.out.size=src.size := by rw [fixed_out,emit_size]
  have same : (areas.mapM (·.meanings m.v.format m.out))=areas.mapM (·.meanings f src) := by
    apply mapSame
    intro a ha
    unfold RuntimeNoteArea.meanings
    rw [fixed_out,emit_read license (List.mem_map.mpr ⟨a,ha,rfl⟩)]
    rfl
  have field : ∀ i<m.v.segments.size, m.v.format.field m.out m.v.format.program
      (o+i*m.v.format.program.size)=m.ph i := by
    intro i hi
    rw [origin]
    exact m.program g i hi
  return ⟨groups.filter (!·.isEmpty),by
    change localRead m.v m.out ls o = _
    dsimp only [localRead]
    rw [length,noteAreas_congr m.v src.size _ _ [ls] field,selected]
    simp only [bound,need,bind,Except.bind,ite_true,pure,Except.pure]
    rw [same,read]⟩

def withoutCache (groups : RetainedNotes) := groups.filterMap fun rows =>
  let keep := rows.filter fun (kind,n,_) => !(kind==nixCacheNoteType.toNat && n==nixCacheOwner)
  if keep.isEmpty then none else some keep

def noteRoles (src : ByteArray) (ws : Words) (f : Format) :
    Except String {old : RoleNotes // roleNotes src=.ok old ∧ roleNotes (emit src ws)=.ok
      (old.map (fun (page,roles) => (page,roles.map withoutCache)))} := do
  let m:=model src ws f
  let ⟨g⟩ ← m.enroll
  let ⟨worlds,chosen⟩ ← getRead (phtWorlds m.v m.ph .both)
  let read := fun (w : Nat×List LoadPages×List Nat) => do
    return (w.1,← w.2.2.mapM (localRead m.v m.out w.2.1))
  let ⟨fresh,projected⟩ ← certifiedMap worlds read fun w => do
    let ⟨groups,ok⟩ ← certifiedMap w.2.2 _ (perOrigin src ws f g w.2.1)
    return ⟨(w.1,groups),by change w.2.2.mapM (localRead m.v m.out w.2.1) = _ at ok; unfold read; rw [ok]; rfl⟩
  let ⟨old,original⟩ ← getRead (roleNotes src)
  let ⟨same⟩ ← demand ((fresh==old.map (fun (p,rs) => (p,rs.map withoutCache)))=true) "projected NOTE group differs"
  have final : roleNotes m.out=.ok fresh := by
    unfold roleNotes visitNoteRoles
    rw [m.parsed g]
    dsimp only [bind,Except.bind]
    dsimp only [View.worldValues]
    rw [programs g .both,chosen]
    exact projected
  return ⟨old,original,by rwa [←show m.out=emit src ws from fixed_out,←beq_iff_eq.mp same]⟩
end CacheRetry
#print axioms CacheRetry.noteRoles
