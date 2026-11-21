import JoinedObjects
import RuntimeRoster
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource

def RosterFrame (q : Project src raw force) (i j : Nat) (r : PathNameRole) : Prop :=
  ∃ ws layers origin, phtWorlds (q.p.model src q.s.view.format).v (q.p.model src q.s.view.format).ph .both = .ok ws ∧
    roleAt ws i j = .ok (layers,origin) ∧ ∀ (t : PathNameSource) (role : PathNameRole),
    t.view = (q.p.model src q.s.view.format).v → role.layers = layers →
    bound role = bound r → symCoord role = symCoord r → runtimeObjects (image q.p src) t role = runtimeObjects src q.s r

def rosterAt (q : Project src raw force) (i j : Nat) (r : PathNameRole) :
    Except String (PLift (RosterFrame q i j r)) := do
  let m := q.p.model src q.s.view.format
  let ⟨ws,hw⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨(layers,origin),hs⟩ ← getRead (roleAt ws i j)
  return ⟨ws,layers,origin,hw,hs,(← q.symbolRoster r layers).down⟩

def withRuntimeRosters (q : Project src raw force) :
    Except String (PLift (∀ (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length), RosterFrame q i j q.s.worlds[i].2[j])) := do
  let atRole := fun (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length) => rosterAt q i j q.s.worlds[i].2[j]
  let ⟨ok⟩ ← demand (∀ i j, (atRole i j).isOk=true) "unlicensed runtime symbol table"
  return ⟨by
    intro i j
    have h := ok i j
    cases e : atRole i j with
    | ok v => exact v.down
    | error => rw [e] at h; contradiction⟩

def fromOriginalWithRosters (src raw : ByteArray) (force : Bool) : Except String {q : Project src raw force //
    ObjectAgreement q ∧ ∀ (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length), RosterFrame q i j q.s.worlds[i].2[j]} := do
  let ⟨q,objects⟩ ← fromOriginalObjects src raw force
  return ⟨q,objects,(← withRuntimeRosters q).down⟩
end SingleSource
