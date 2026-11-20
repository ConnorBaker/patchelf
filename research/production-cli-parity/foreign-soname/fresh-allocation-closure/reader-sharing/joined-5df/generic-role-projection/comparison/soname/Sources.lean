import OldVersion
import OldLinked
import OldRelocs
import SonameProjection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.Soname

structure Facts (v : View) (src : ByteArray) (ws : Words) (role : DynamicStringRole) where
  identified : identify src = .ok v.format
  index : Nat
  ix : uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC" = .ok index
  bound : index < v.segments.size
  dyn : Span
  region : v.backing src (v.format.field src v.format.program (v.phBase index) .address)
    (v.format.field src v.format.program (v.phBase index) .fileSize) = .ok dyn
  pos : dyn.pos = v.format.field src v.format.program (v.phBase index) .offset
  old : Array (Nat × Nat)
  rows : v.format.rows src dyn = .ok old
  pred : {rs // v.format.rows (emit src ws) dyn = .ok rs}
  qual : qualifyRows v.format src ws dyn old.size = .ok pred
  actual : role.rows = pred.val
  pv : Nat
  pl : Nat
  addr : dynamicValue pred.val 5 coordinate missing = .ok pv
  size : dynamicValue pred.val 10 coordinate missing = .ok pl
  backing : v.backing src pv pl = .ok role.pool

private theorem demand_ok {P : Prop} [Decidable P] {why} (h : P) : demand P why = .ok ⟨h⟩ := by simp [demand,h]
private theorem mark_ok {a : α} (h : x = .ok a) : marked x = .ok ⟨a,h⟩ := by cases h; rfl
private theorem directFacts {v src ws h q} (ident : identify src = .ok v.format)
    (passed : qualifyDirectRole v src ws h = .ok q) : Nonempty (Facts v src ws q.val) := by
  simp only [qualifyDirectRole,bind,Except.bind,pure,Except.pure] at passed
  repeat' split at passed <;> try contradiction
  cases passed
  rename_i _ i _ _ bound _ _ area _ _ pos _ _ old hoid _ q hq _ va _ _ len _ _ pool _ _ _ _
  exact ⟨⟨ident,i.val,i.property,bound.down,area.val,area.property,pos.down,old,hoid,q,hq,rfl,va.val,len.val,
    va.property,len.property,pool.property⟩⟩

theorem facts {v src ws text vr r} (passed : qualifyProjection v src ws (sonameRequest · text) id vr = .ok r) :
    Nonempty (Facts v src ws r.role) := by
  simp only [qualifyProjection,bind,Except.bind,pure,Except.pure] at passed
  repeat' split at passed <;> try contradiction
  cases passed
  rename_i _ fmtW _ _ eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ role hr hp run _ _ _ _ _ _
  obtain ⟨fmt,hfmt⟩ := fmtW
  have agree : fmt = v.format := by cases fmt; cases h : v.format; have z := eq.down; simp_all
  exact directFacts (hfmt.trans (congrArg Except.ok agree)) run
end Patchelf.Research.Soname
