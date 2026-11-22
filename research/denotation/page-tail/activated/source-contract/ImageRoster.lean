import PayloadPage
import ImageObject
import MovedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.ImageObjects
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private abbrev Both (a b : E α) := {x // a=.ok x ∧ b=.ok x}

private def aligned (f : α → E γ) (g : β → E γ) (step : ∀ x y, E (Both (f x) (g y))) :
    (xs : List α) → (ys : List β) → E (Both (xs.mapM f) (ys.mapM g))
  | [],[] => pure ⟨[],rfl,rfl⟩
  | x::xs,y::ys => do
    let ⟨z,h,k⟩ ← step x y
    let ⟨zs,hs,ks⟩ ← aligned f g step xs ys
    return ⟨z::zs,by simp only [List.mapM_cons,h,hs,bind,Except.bind];rfl,
      by simp only [List.mapM_cons,k,ks,bind,Except.bind];rfl⟩
  | _,_ => throw "changed object roster length"

private def entry (v : View) (b : ByteArray) (ls : List LoadPages) (page : Nat) (o : ObjectLocation) : E ObjectValue := do
  return (o.table,o.symbol,o.file.map (·.bytes b), ← objectPayload v b ls o.memory page)

private def values (r : Moved.Image src) (t : PathNameSource) (x y : PathNameRole)
    (xs ys : List ObjectLocation) (page next : Nat) : E (Both (objectValues r.before.view src x.layers xs page)
      (objectValues t.view r.clean y.layers ys next)) :=
  do
  let ⟨lo⟩ ← demand (Layout.roundUp src.size 4096 ≤ Layout.roundUp src.size page) "original backing-page order"
  let ⟨hi⟩ ← demand (Layout.roundUp r.file.size 4096 ≤ Layout.roundUp r.file.size next) "projected backing-page order"
  have after : Layout.roundUp r.clean.size 4096 ≤ Layout.roundUp r.clean.size next := by simpa only [r.fileActual] using hi
  aligned (entry r.before.view src x.layers page) (entry t.view r.clean y.layers next) (fun a b => do
    let ⟨id⟩ ← demand (a.table=b.table ∧ a.symbol=b.symbol) "changed object identity"
    let ⟨file⟩ ← demand (a.file.map (·.bytes src)=b.file.map r.file.window) "changed declared object bytes"
    let ⟨p,old,dst⟩ ← payload r r.before.view t.view x.layers y.layers a.memory b.memory
    have oldPage := PayloadPage.widen _ _ _ _ lo old
    have dstPage := PayloadPage.widen _ _ _ _ after dst
    have wire : a.file.map (·.bytes src)=b.file.map (·.bytes r.clean) := by simpa only [r.fileActual] using file
    return ⟨(a.table,a.symbol,a.file.map (·.bytes src),p),by simp only [entry,oldPage,bind,Except.bind];rfl,
      by simp only [entry,dstPage,bind,Except.bind,pure,Except.pure];rw [id.1,id.2,wire]⟩) xs ys

private def role (b : ByteArray) (s : PathNameSource) (xs : List ObjectLocation) (page : Nat) (x : PathNameRole) := do
  return (← objectValues s.view b x.layers xs page, ← runtimeObjectValues b s x page)

private def world (b : ByteArray) (s : PathNameSource) (xs : List ObjectLocation) (w : Nat × List PathNameRole) := do
  return (w.1, ← w.2.mapM (role b s xs w.1))

private def contents (r : Moved.Image src) (t : PathNameSource) (xs ys : List ObjectLocation)
    (page next : Nat) (x y : PathNameRole) : E (Both (role src r.before xs page x) (role r.clean t ys next y)) := do
  let ⟨a,old⟩ ← getRead (runtimeObjects src r.before x)
  let ⟨b,dst⟩ ← getRead (Moved.runtime r.file t y)
  have acquired : runtimeObjects r.clean t y=.ok b := by simpa only [r.fileActual] using dst
  let ⟨d,da,db⟩ ← values r t x y xs ys page next
  let ⟨u,ua,ub⟩ ← values r t x y a b page next
  return ⟨(d,u),by simp only [role,runtimeObjectValues,old,da,ua,bind,Except.bind];rfl,
    by simp only [role,runtimeObjectValues,acquired,db,ub,bind,Except.bind];rfl⟩

private def within (size : Nat) (decl : List ObjectLocation) : E PUnit :=
  forIn decl PUnit.unit fun obj _ => do
    need (obj.file.all (·.within size)) "object outside source file"
    return .yield PUnit.unit

private def linked (b : SourceReads.File) (s : PathNameSource) (xs : List ObjectLocation) :=
  xs.map (fun x => (x.table,x.symbol,x.file.map b.window)) ++
    (FixedOrigin.Objects.markers (b.field s.view.format) s).map (fun (table,row) => (table,row,none))

/-- Compare every declared and independently mapped symbol at the positions observed
    by initialObjects. LOAD addresses may differ between the original and clean roles. -/
def allAt (r : Moved.Image src) (t : PathNameSource) (ht : pathNameSource r.clean=.ok (some t)) :
    E (Both (initialObjects src) (initialObjects r.clean)) := do
  let ⟨xs,old⟩ ← getRead (pathObjects src r.before)
  let ⟨ys,dst⟩ ← getRead (FixedOrigin.Objects.acquire r.file.size (r.file.field t.view.format) t)
  let ⟨.unit,a⟩ ← getRead (within src.size xs)
  let ⟨.unit,b⟩ ← getRead (within r.file.size ys)
  let left := linked (SourceReads.actual src) r.before xs
  let ⟨fixed⟩ ← demand (left=linked r.file t ys) "changed declared object file, marker, or identity"
  let ⟨ws,wa,wb⟩ ← aligned (world src r.before xs) (world r.clean t ys) (fun (p,as) (q,bs) => do
    let ⟨same⟩ ← demand (p=q) "changed object page size"
    let ⟨cs,ha,hb⟩ ← aligned _ _ (contents r t xs ys p q) as bs
    return ⟨(p,cs),by simp only [world,ha,bind,Except.bind];rfl,
      by simp only [world,hb,bind,Except.bind];rw [same];rfl⟩) r.before.worlds t.worlds
  have acquired : pathObjects r.clean t=.ok ys := by simpa only [r.fileActual] using dst
  return ⟨(left,ws),by
    unfold initialObjects
    rw [r.original]
    change initialObjectsAt src r.before=.ok _
    unfold initialObjectsAt
    rw [old]
    change (within src.size xs >>= fun _ => do return (left,←r.before.worlds.mapM (world src r.before xs)))=_
    rw [a];simp only [wa,bind,Except.bind];rfl,
    by
      unfold initialObjects
      rw [ht]
      change initialObjectsAt r.clean t=.ok _
      unfold initialObjectsAt
      rw [acquired]
      change (within r.clean.size ys >>= fun _ => do return (linked (SourceReads.actual r.clean) t ys,←t.worlds.mapM (world r.clean t ys)))=_
      rw [r.fileActual] at b fixed
      change within r.clean.size ys=.ok PUnit.unit at b
      rw [b,fixed];simp only [wb,bind,Except.bind];rfl⟩

end Moved.ImageObjects
