import JoinedObjects
import RuntimeRoster
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private abbrev Read (a : Except String α) := { x : α // a = .ok x }

private def traverse (f : α → Except String β) (realize : (x : α) → Except String (Read (f x))) :
    (xs : List α) → Except String (Read (xs.mapM f))
  | [] => return ⟨[],rfl⟩
  | x::xs => do
    let ⟨y,hy⟩ ← realize x
    let ⟨ys,hs⟩ ← traverse f realize xs
    return ⟨y::ys,by simp only [List.mapM_cons,hy,hs,bind,Except.bind]; rfl⟩

private def values (b : ByteArray) (s : PathNameSource) (decl : List ObjectLocation) (r : PathNameRole) := do
  let d ← objectValues s.view b r.layers decl
  let a ← runtimeObjectValues b s r
  return (d,a)

private def Project.roleContents (q : Project src raw force) (t : PathNameSource)
    (geometry : t.view = (q.p.model src q.s.view.format).v) (decl : List ObjectLocation) (r : PathNameRole) :
    Except String (Read (values (image q.p src) t decl r)) := do
  let ⟨frame⟩ ← q.symbolRoster r r.layers
  let ⟨dyn,roster⟩ ← getRead (runtimeObjects src q.s r)
  let ⟨d,hd⟩ ← getRead (objectValues t.view src r.layers decl)
  let ⟨a,ha⟩ ← getRead (objectValues t.view src r.layers dyn)
  let ⟨ds⟩ ← q.storage t.view r.layers decl
  let ⟨rs⟩ ← q.storage t.view r.layers dyn
  return ⟨(d,a),by
    simp only [values,runtimeObjectValues,frame t r geometry rfl rfl rfl,roster,ds,rs,hd,ha,bind,Except.bind]
    rfl⟩

private def within (size : Nat) (decl : List ObjectLocation) : Except String PUnit :=
  forIn decl PUnit.unit fun obj _ => do
    need (obj.file.all (·.within size)) "object outside source file"
    return .yield PUnit.unit

private def declValues (b : ByteArray) (decl : List ObjectLocation) :=
  decl.map fun o => (o.table,o.symbol,o.file.map (·.bytes b))

def Project.completeObjects (q : Project src raw force) (t : PathNameSource)
    (elected : pathNameSource (image q.p src) = .ok (some t))
    (geometry : t.view = (q.p.model src q.s.view.format).v)
    (location : pathObjects (image q.p src) t = pathObjects src q.s)
    (markers : structuredObjects (image q.p src) t = structuredObjects src q.s) :
    Except String (PLift (∃ v, initialObjects src = .ok v ∧ initialObjects (image q.p src) = .ok v)) := do
  let ⟨old,ho⟩ ← getRead (initialObjects src)
  let ⟨decl,original⟩ ← getRead (pathObjects src q.s)
  let ⟨.unit,bounds⟩ ← getRead (within src.size decl)
  let ⟨files⟩ ← q.files decl
  let world := fun (w : Nat × List PathNameRole) => do
    let rs ← w.2.mapM (values (image q.p src) t decl)
    pure (w.1,rs)
  let step := fun (w : Nat × List PathNameRole) => do
    let ⟨rs,hr⟩ ← traverse _ (q.roleContents t geometry decl) w.2
    return (⟨(w.1,rs),by simp only [world,hr]; rfl⟩ : Read (world w))
  let ⟨ws,worlds⟩ ← traverse world step t.worlds
  let dec := declValues src decl ++ (structuredObjects src q.s).map fun (table,row) => (table,row,none)
  let ⟨eq⟩ ← demand (((dec,ws) : InitialObjectMeaning) == old) "initial object data changed"
  have equal := eq_of_beq eq
  return ⟨old,ho,by
    unfold initialObjects
    rw [elected]
    dsimp only [bind,Except.bind]
    unfold initialObjectsAt
    rw [location,original]
    dsimp only [bind,Except.bind]
    change (within (image q.p src).size decl >>= fun _ =>
      t.worlds.mapM world >>= fun out => pure (declValues (image q.p src) decl ++
        (structuredObjects (image q.p src) t).map (fun (table,row) => (table,row,none)),out)) = _
    rw [show (image q.p src).size=src.size by simp [image,emit_size],bounds,worlds,markers]
    exact congrArg Except.ok (by simpa only [declValues,files] using equal)⟩

end SingleSource
