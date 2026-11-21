import Observer
open Patchelf Elf ClassView I386Image StoredNeeded PoolReferents
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource

abbrev World := Nat × List LoadPages × List Nat
def roleAt (ws : List World) (i j : Nat) : Except String (List LoadPages × Nat) := do
  let some (_,ls,origins) := ws[i]? | throw "missing page world"
  let some o := origins[j]? | throw "missing PHT origin"
  return (ls,o)

def mappedRead (out : ByteArray) (i j : Nat) := do
  let v ← view out
  let ws ← phtWorlds v (fun n => v.format.field out v.format.program (v.phBase n)) .both
  let (ls,o) ← roleAt ws i j
  let (_,rs) ← v.mappedDynamic out ls o
  let (_,pool) ← v.mappedPool out ls rs
  pathRoleStrings pool rs

def runtime (p : Plan) (src raw : ByteArray) (f : Format) (h : First src raw p)
    (g : (p.model src f).Frame) (i j : Nat) (old : PathNameRole) :
    Except String (PLift (mappedRead (image p src) i j = pathRoleStrings old.pool old.rows)) := do
  let m := p.model src f
  let ⟨ws,elect⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨(ls,o),atRole⟩ ← getRead (roleAt ws i j)
  let es := dynamic m.v m.ph
  let some extent := es[0]? | throw "missing projected PT_DYNAMIC"
  let ⟨sole⟩ ← demand (es=#[extent] ∧ o=m.v.pht.pos) "requires sole DYNAMIC and nominal PHT"
  have ext : m.v.dynamicExtents m.out o = #[extent] := by
    refine (electDynamic _ _ _ _ ?_).trans sole.1
    intro k hk
    rw [sole.2]; exact m.program g k hk
  let some pos := pageOrigin ls extent | throw "non-affine active DYNAMIC"
  let s : Span := ⟨pos,extent.len⟩
  let ⟨table⟩ ← mapped m g ls s extent.pos
  let rs := old.rows.map (changes p raw)
  let ⟨rows⟩ ← decoded m g s rs
  let ⟨fit⟩ ← demand (extent.len%m.format.dynamic.size=0) "partial DYNAMIC"
  have active : m.v.activeRuntimeRows m.out extent.pos extent.len (some ls) = .ok rs := by
    unfold View.activeRuntimeRows; dsimp only
    have full : extent.len/m.v.format.dynamic.size*m.v.format.dynamic.size=extent.len := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero fit)
    rw [full,table]
    simpa only [bind_pure] using rows
  have dyn : m.v.mappedDynamic m.out ls o=.ok (extent.pos,rs) := by
    rw [View.mappedDynamic,ext]
    change (do let r ← m.v.activeRuntimeRows m.out extent.pos extent.len (some ls); pure (extent.pos,r)) = _
    rw [active]; rfl
  let ⟨origin⟩ ← mapped m g ls p.area p.address
  let coord := fun tag => dynamicValue rs tag "runtime string-table coordinate" "missing tag"
  let ⟨a,ha⟩ ← getRead (coord 5)
  let ⟨n,hn⟩ ← getRead (coord 10)
  let ⟨shape⟩ ← demand (a=p.address ∧ n=p.area.len ∧
    old.pool=p.base.pool ∧ readable p.base.pool old.rows=true) "original pool coordinates or reads"
  have pool : m.v.mappedPool m.out ls rs = .ok (p.address,copied p raw) := by
    unfold View.mappedPool
    change (do let a ← coord 5; let n ← coord 10; let b ← m.v.runtimeBytes (some ls) m.out a n; pure (a,b)) = _
    rw [ha,hn]; dsimp only [bind,Except.bind]
    rw [shape.1,shape.2.1,View.runtimeBytes,origin]
    change .ok (p.address,p.area.bytes m.out) = (Except.ok (ε:=String) _)
    rw [show m.out=image p src from model_out,h.wire]
  return ⟨by
    rw [←show m.out=image p src from model_out]
    rw [mappedRead,m.parsed g]; dsimp only [bind,Except.bind]
    rw [(worlds (m:=m) g).trans elect]; dsimp only [bind,Except.bind]
    rw [atRole]; dsimp only [bind,Except.bind]
    rw [dyn]; dsimp only [bind,Except.bind]
    rw [pool]; dsimp only [bind,Except.bind]
    rw [shape.2.2.1]
    exact PoolReferents.role (by
      intro r hr ht; simpa [ht] using Array.all_eq_true'.mp shape.2.2.2 r hr)⟩
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
