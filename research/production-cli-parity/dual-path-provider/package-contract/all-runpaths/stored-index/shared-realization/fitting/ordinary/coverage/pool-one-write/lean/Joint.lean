import MappedNames
import Success
open Patchelf Elf ClassView MappedPathSet MappedCertificate PoolSource I386Image
namespace SingleSource

def Declared (q : Project src raw force) (i : Nat) : Prop :=
  ∃ ord link old, (links q.s.view)[i]?=some (ord,link) ∧ q.s.linked[i]?=some old ∧
    linkedRead (image q.p src) ord= .ok (names q old)

def linkOK (q : Project src raw force) (i : Fin q.s.linked.size) : Except String (PLift (Declared q i)) := do
  let ⟨ok⟩ ← resolved q q.s.linked[i]
  let ⟨h⟩ ← q.linked i
  return ⟨by
    obtain ⟨ord,link,r,pos,atRole,rd⟩ := h
    rw [getElem?_pos q.s.linked i.val i.isLt] at atRole
    cases Option.some.inj atRole
    exact ⟨ord,link,_,pos,getElem?_pos q.s.linked i.val i.isLt,rd.trans ok⟩⟩

def worldOK (q : Project src raw force) (i j : Nat) (r : PathNameRole) :
    Except String (PLift (mappedRead (image q.p src) i j=.ok (names q r))) := do
  let ⟨r1⟩ ← q.mappedNames i j r
  let ⟨r2⟩ ← resolved q r
  return ⟨r1.trans r2⟩

structure Agreement (q : Project src raw force) : Prop where
  selected : Single.moveRawPool src q.s raw force=.ok (image q.p src)
  mappedRows : obligation q
  declared : ∀ i : Fin q.s.linked.size, Declared q i
  mapped : ∀ (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length),
    mappedRead (image q.p src) i j= .ok (names q q.s.worlds[i].2[j])

private theorem holds {p : Prop} (r : Except String (PLift p)) (h : r.isOk=true) : p := by
  cases r with | error e => contradiction | ok v => exact v.down

def agree (q : Project src raw force) : Except String (PLift (Agreement q)) := do
  let ⟨reached⟩ ← q.complete
  let ⟨allWorlds⟩ ← MappedCertificate.all q
  let elected := fun (i : Fin q.s.worlds.length) (j : Fin q.s.worlds[i].2.length) =>
    worldOK q i j q.s.worlds[i].2[j]
  let ⟨link⟩ ← demand (∀ i : Fin q.s.linked.size, (linkOK q i).isOk=true) "linked owner or compacted rows"
  let ⟨named⟩ ← demand (∀ i j, (elected i j).isOk=true) "mapped name pool"
  return ⟨reached,allWorlds,fun i => holds _ (link i),fun i j => holds _ (named i j)⟩

def fromOriginal (src raw : ByteArray) (force : Bool) : Except String { q : Project src raw force // Agreement q } := do
  let q ← acquire src raw force
  return ⟨q,(← agree q).down⟩
end SingleSource
