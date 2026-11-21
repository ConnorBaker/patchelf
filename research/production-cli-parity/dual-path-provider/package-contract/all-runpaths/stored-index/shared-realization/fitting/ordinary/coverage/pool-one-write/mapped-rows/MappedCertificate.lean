import Placed
open Patchelf Elf ClassView StoredNeeded I386Image
namespace Patchelf.Elf.ClassView.MappedPathSet.MappedCertificate
open PoolSource

abbrev Result := Nat × Nat × Nat × Array (Nat × Nat)
def actual (out : ByteArray) (i j : Nat) : Except String Result := do
  let v ← view out
  let ws ← phtWorlds v (fun k => v.format.field out v.format.program (v.phBase k)) .both
  let some (page,ls,os) := ws[i]? | throw "missing world"
  let some origin := os[j]? | throw "missing origin"
  let (va,rows) ← v.mappedDynamic out ls origin
  return (page,origin,va,rows)

def atOrigin (m : Model) (g : m.Frame) (i j : Nat) (wanted : Array (Nat × Nat)) :
    Except String { x : Result // x.2.2.2 = wanted ∧ actual m.out i j = .ok x } := do
  let ⟨ws,elect⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨some (page,ls,os),h⟩ ← getRead (pure (ws[i]?) : Except String _) | throw "missing world"
  let ⟨some o,ho⟩ ← getRead (pure (os[j]?) : Except String _) | throw "missing origin"
  let pos := fun k => o+k*m.format.program.size
  let ph := fun k => m.row m.format.program (pos k)
  let ⟨fit⟩ ← demand (∀ k : Fin m.v.segments.size, m.support m.format.program (pos k)) "PHT row outside source"
  let es := dynamic m.v ph
  let some e := es[0]? | throw "no mapped DYNAMIC"
  let ⟨sole⟩ ← demand (es=#[e]) "ambiguous mapped DYNAMIC"
  have ext := (electDynamic m.v m.out ph o fun k hk => rowAt_eq _ _ g.install (fit ⟨k,hk⟩)).trans sole
  let n := e.len/m.format.dynamic.size*m.format.dynamic.size
  let some base := pageOrigin ls ⟨e.pos,n⟩ | throw "non-affine mapped rows"
  let s : Span := ⟨base,n⟩
  let ⟨origin⟩ ← mapped m g ls s e.pos
  let ⟨values⟩ ← decoded m g s wanted
  have active : m.v.activeRuntimeRows m.out e.pos e.len (some ls) = .ok wanted := by
    unfold View.activeRuntimeRows; dsimp only
    rw [show m.v.runtimeOrigin (some ls) m.out e.pos (e.len/m.v.format.dynamic.size*m.v.format.dynamic.size) = .ok s from origin]
    simpa only [bind_pure] using values
  have dyn : m.v.mappedDynamic m.out ls o = .ok (e.pos,wanted) := by
    rw [View.mappedDynamic,ext]
    change (do let r ← m.v.activeRuntimeRows m.out e.pos e.len (some ls); pure (e.pos,r)) = _
    rw [active]; rfl
  return ⟨(page,o,e.pos,wanted),rfl,by
    rw [actual,m.parsed g]; dsimp only [bind,Except.bind]
    rw [(worlds (m:=m) g).trans elect]; dsimp only [bind,Except.bind]
    have hw : ws[i]?=some (page,ls,os) := Except.ok.inj h
    have hp : os[j]?=some o := Except.ok.inj ho
    simp only [hw,hp,dyn]; rfl⟩
end Patchelf.Elf.ClassView.MappedPathSet.MappedCertificate
