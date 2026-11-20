import WindowSchedule
import PathRoleOrigins
import GrowingPathSource
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Research.MappedWire
namespace FixedOrigin.GrowingNames.Transport
private def check (p : Prop) [Decidable p] (s : String) : E (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error s
structure RoleSchedule (s : PathNameSource) (rs : Rows) : Prop where
  linked : ∀ x ∈ s.linked, x.rows = rs
  mapped : ∀ w ∈ s.worlds, ∀ x ∈ w.2, x.rows = rs

attribute [local irreducible] pathNameSource core in
def readSchedule (q : Schedule t base len fresh) (m : PlannedView t) (src : ByteArray)
    (r : FileTrailer.Interval) (ord : r.start ≤ r.stop) (old : r.stop ≤ src.size) (cl : Clear t r)
    (s : PathNameSource) (seen : pathNameSource (filled src t r) = .ok (some s)) :
    E (PLift (RoleSchedule s (q.before.map (edit base len fresh)))) := do
  let dst := filled src t r
  let ⟨facts⟩ ← imageFacts m src r ord old cl
  let ⟨fmt⟩ ← check (m.v.format = Wire.little) "ELF64 little-endian rows"
  let c ← captureRuntime m
  let ⟨fit,wire⟩ := restored_window m src r ord old cl q.window
  have inside : q.span.within dst.size := by simpa [Span.within] using fit
  have numeric := q.decode dst inside wire
  let ⟨links⟩ ← check (∀ i : Fin s.linked.size, (s.linked[i]).extent = q.span) "linked DYNAMIC coordinate"
  let ⟨geometry⟩ ← check (∀ i : Fin s.worlds.length, ∀ j : Fin s.worlds[i].2.length,
    ∃ k : Fin c.worlds.length, c.worlds[k].1.2.1 = s.worlds[i].2[j].layers ∧
    s.worlds[i].2[j].phtOrigin ∈ c.worlds[k].1.2.2 ∧ c.worlds[k].2.plan.dynamic = q.span) "mapped DYNAMIC coordinate"
  return ⟨by
    obtain ⟨f,id,view,ls,ws⟩ := FixedOrigin.Normal.actualRows seen
    have fEq := Except.ok.inj (id.symm.trans facts.active.format)
    have vEq := Except.ok.inj (view.symm.trans facts.viewOk)
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
      have h := (ls _ hx).1
      change f.rows dst _ = _ at h
      have coordinate : s.linked[i].extent = q.span := links ⟨i,hi⟩
      rw [fEq,fmt,coordinate] at h
      have cap : q.span.len / 16 * 16 = q.span.len := by have := q.width; omega
      change Wire.little.rows dst ⟨q.span.pos,q.span.len /16*16⟩ = _ at h
      rw [cap] at h
      exact Except.ok.inj (h.symm.trans numeric)
    · intro w hw x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hw
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
      let x := s.worlds[i].2[j]
      obtain ⟨k,key,origin,span⟩ := geometry ⟨i,hi⟩ ⟨j,hj⟩
      let item := c.worlds[k]
      let p := item.2.plan
      have ex := (item.2.restored c.width src r ord old cl x.phtOrigin origin).1
      have rd := (ws _ hw _ hx).1
      change s.view.mappedDynamic dst x.layers x.phtOrigin = .ok (x.extent.pos,x.rows) at rd
      change item.1.2.1 = x.layers at key
      change m.v.dynamicExtents dst x.phtOrigin = #[p.dynVA] at ex
      rw [vEq,←key,View.mappedDynamic,ex] at rd
      have cap := p.length.trans (congrArg Span.len span)
      have orig : m.v.runtimeOrigin (some item.1.2.1) dst p.dynVA.pos q.span.len = .ok q.span := by
        have pg := p.mappedDynamic
        rw [span] at pg
        change q.span.pos+q.span.len ≤ dst.size at fit
        simp only [View.runtimeOrigin,pg,need,decide_eq_true fit,if_true,pure_bind];rfl
      have active : m.v.activeRuntimeRows dst p.dynVA.pos p.dynVA.len (some item.1.2.1) =
          .ok (q.before.map (edit base len fresh)) := by
        change p.dynVA.len/m.v.format.dynamic.size*m.v.format.dynamic.size = q.span.len at cap
        rw [View.activeRuntimeRows,cap,orig]; simp only [fmt,numeric,bind_pure]
      change (do return (p.dynVA.pos, ← m.v.activeRuntimeRows dst p.dynVA.pos p.dynVA.len (some item.1.2.1))) = _ at rd
      rw [active] at rd
      exact (congrArg Prod.snd (Except.ok.inj rd)).symm⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.readSchedule
