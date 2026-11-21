import ObjectBytes
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image

namespace SingleSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def Project.storage (q : Project src raw force) (v : View) (ls : List LoadPages) (objs : List ObjectLocation) :
    Except String (PLift (objectValues v (image q.p src) ls objs = objectValues v src ls objs)) := do
  match objs with
  | [] => return ⟨rfl⟩
  | o::rest =>
    let ⟨mem⟩ ← q.memory v ls o.memory
    let file : Except String (PLift (o.file.map (·.bytes (image q.p src)) = o.file.map (·.bytes src))) := do
      match h : o.file with
      | none => return ⟨rfl⟩
      | some a =>
        let ⟨eq⟩ ← q.held a
        return ⟨congrArg some eq⟩
    let ⟨phys⟩ ← file
    let ⟨tail⟩ ← q.storage v ls rest
    return ⟨by
      unfold objectValues at tail ⊢
      simp only [List.mapM_cons,phys,mem,tail]⟩

/-- The two object rosters are elected from the original by the same routines used
    by initialObjectsAt. Page layers are freshly elected on the observed image. -/
def objectRead (input : ByteArray) (i j : Nat) (declared runtime : List ObjectLocation) := do
  let v ← view input
  let ws ← phtWorlds v (fun k => v.format.field input v.format.program (v.phBase k)) .both
  let (ls,_) ← roleAt ws i j
  return (← objectValues v input ls declared, ← objectValues v input ls runtime)

def Observed (q : Project src raw force) (i j : Nat) (decl : List ObjectLocation) (r : PathNameRole) : Prop :=
    ∃ dyn vals,
      runtimeObjects src q.s r=.ok dyn ∧
      (do return (← objectValues q.s.view src r.layers decl, ← objectValues q.s.view src r.layers dyn))=.ok vals ∧
      objectRead (image q.p src) i j decl dyn=.ok vals

def Project.objectsAt (q : Project src raw force) (i j : Nat) (decl : List ObjectLocation)
    (r : PathNameRole) : Except String (PLift (Observed q i j decl r)) := do
  let m := q.p.model src q.s.view.format
  let ⟨dyn,hdyn⟩ ← getRead (runtimeObjects src q.s r)
  let ⟨ws,hw⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨(ls,o),hs⟩ ← getRead (roleAt ws i j)
  let ⟨ds,hds⟩ ← getRead (objectValues q.s.view src r.layers decl)
  let ⟨rs,hrs⟩ ← getRead (objectValues q.s.view src r.layers dyn)
  let ⟨sd⟩ ← q.storage m.v ls decl
  let ⟨sr⟩ ← q.storage m.v ls dyn
  let ⟨ds',d'⟩ ← getRead (objectValues m.v src ls decl)
  let ⟨rs',r'⟩ ← getRead (objectValues m.v src ls dyn)
  let ⟨values⟩ ← demand ((ds==ds')=true ∧ (rs==rs')=true) "original object contents differ at projected LOAD backing"
  return ⟨dyn,(ds,rs),hdyn,by rw [hds,hrs]; rfl,by
    rw [←show m.out=image q.p src from model_out,objectRead,m.parsed q.frame]
    dsimp only [bind,Except.bind]
    rw [(worlds (m:=m) q.frame).trans hw]; dsimp only [bind,Except.bind]
    rw [hs]; dsimp only [bind,Except.bind]
    rw [show m.out=image q.p src from model_out,sd.trans d',sr.trans r',←(eq_of_beq values.1),←(eq_of_beq values.2)]; rfl⟩
end SingleSource
