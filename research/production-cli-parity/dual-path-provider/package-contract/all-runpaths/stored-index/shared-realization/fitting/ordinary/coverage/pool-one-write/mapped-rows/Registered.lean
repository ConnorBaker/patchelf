import MappedCertificate
import SingleSource
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource SingleSource
namespace Patchelf.Elf.ClassView.MappedPathSet.MappedCertificate

def roster (b : ByteArray) : Except String (List (Nat × Nat)) := do
  let v ← view b
  let ws ← phtWorlds v (fun k => v.format.field b v.format.program (v.phBase k)) .both
  return ws.map fun (page,_,os) => (page,os.length)

private theorem exists_ok {α : Type} {P : α → Prop} (r : Except String {x // P x}) (h : r.isOk = true) :
    ∃ x, P x := by
  cases r with
  | error e => contradiction
  | ok x => exact ⟨_,x.property⟩

def obligation (q : Project src raw force) : Prop :=
  roster (image q.p src) = .ok (q.s.worlds.map fun (page,rs) => (page,rs.length)) ∧
  ∀ (w : Fin q.s.worlds.length) (j : Fin (q.s.worlds[w].2.length)), ∃ x,
    x.2.2.2 = SingleSource.rows q q.s.worlds[w].2[j] ∧ actual (image q.p src) w j = .ok x

def all (q : Project src raw force) : Except String (PLift (obligation q)) := do
  let m := q.p.model src q.s.view.format
  let original : List (Nat × Nat) := q.s.worlds.map fun (page,rs) => (page,rs.length)
  let wanted := fun (w : Fin q.s.worlds.length) (j : Fin (q.s.worlds[w].2.length)) =>
    SingleSource.rows q (q.s.worlds[w].2[j])
  let ⟨ws,hw⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨same⟩ ← demand ((ws.map fun (x : Nat × List LoadPages × List Nat) => (x.1,x.2.2.length)) = original) "different registered page/role counts"
  let run := fun (w : Fin q.s.worlds.length) (j : Fin (q.s.worlds[w].2.length)) => atOrigin m q.frame w j (wanted w j)
  let ⟨good⟩ ← demand (∀ w j, (run w j).isOk = true) "mapped rows differ from original request projection"
  return ⟨by
    constructor
    · rw [←show m.out=image q.p src from model_out,roster,m.parsed q.frame]
      dsimp only [bind,Except.bind]; rw [(worlds (m:=m) q.frame).trans hw]
      exact congrArg Except.ok same
    · intro w j
      rw [←show m.out=image q.p src from model_out]
      exact exists_ok (run w j) (good w j)⟩
end Patchelf.Elf.ClassView.MappedPathSet.MappedCertificate
