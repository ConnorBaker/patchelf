import ObjectRead
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image

namespace SingleSource

def Project.files (q : Project src raw force) (objs : List ObjectLocation) :
    Except String (PLift (objs.map (fun o => (o.table,o.symbol,o.file.map (·.bytes (image q.p src)))) =
      objs.map (fun o => (o.table,o.symbol,o.file.map (·.bytes src))))) := do
  match objs with
  | [] => return ⟨rfl⟩
  | o::rest =>
    let ⟨tail⟩ ← q.files rest
    match h : o.file with
    | none => return ⟨by simp [h,tail]⟩
    | some a =>
      let ⟨same⟩ ← q.held a
      return ⟨by simp [h,tail,same]⟩

structure ObjectAgreement (q : Project src raw force) : Prop extends Agreement q where
  objects : ∃ decl, pathObjects src q.s=.ok decl ∧
    decl.map (fun o => (o.table,o.symbol,o.file.map (·.bytes (image q.p src)))) =
      decl.map (fun o => (o.table,o.symbol,o.file.map (·.bytes src))) ∧
    ∀ (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length),
      Observed q i j decl q.s.worlds[i].2[j]

def fromOriginalObjects (src raw : ByteArray) (force : Bool) :
    Except String {q : Project src raw force // ObjectAgreement q} := do
  let ⟨q,agreement⟩ ← fromOriginal src raw force
  let ⟨decl,elected⟩ ← getRead (pathObjects src q.s)
  let ⟨files⟩ ← q.files decl
  let atRole := fun (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length) =>
    q.objectsAt i j decl q.s.worlds[i].2[j]
  let ⟨accepted⟩ ← demand (∀ i j, (atRole i j).isOk=true) "retained object support or elected contents changed"
  return ⟨q,agreement,decl,elected,files,by
    intro i j; have yes := accepted i j
    cases h : atRole i j with
    | error => rw [h] at yes; contradiction
    | ok x => exact x.down⟩

end SingleSource
