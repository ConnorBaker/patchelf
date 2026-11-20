import AllocationBacking
import Patchelf.Elf.ClassDynamicReadback
import Patchelf.Elf.PathSymbolNames
namespace Patchelf.Research.MappedWire
open Elf Elf.ClassView
abbrev Rows := Array (Nat × Nat)

private theorem field_window (f : Format) (b : ByteArray) (s : Span) (schema : Schema)
    (off : Nat) (fit : s.pos+s.len ≤ b.size) (bound : off+schema.size ≤ s.len) (k : Slot) :
    f.field b schema (s.pos+off) k = f.field (s.bytes b) schema off k := by
  let a := schema.locate k off
  have lim := schema.locate_bounds off k
  have loc : schema.locate k (s.pos+off) = ⟨s.pos+a.pos,a.len⟩ := by
    simp only [a,Schema.locate_offset schema k (s.pos+off),Schema.locate_offset schema k off,Nat.add_assoc]
  simp only [Format.field,loc]
  exact (s.read_bytes b fit f a.pos a.len (by dsimp [a]; omega)).symm

def ph (v : View) (wire : ByteArray) (i : Nat) := v.format.field wire v.format.program (i*v.format.program.size)

theorem ph_fields (v : View) (b wire : ByteArray) (inside : v.pht.pos+v.pht.len ≤ b.size)
    (size : v.segments.size*v.format.program.size ≤ v.pht.len) (window : v.pht.bytes b = wire)
    (i : Nat) (hi : i < v.segments.size) :
    v.format.field b v.format.program (v.phBase i) = ph v wire i := by
  funext k
  have endp := Nat.mul_le_mul_right v.format.program.size (show i+1 ≤ v.segments.size by omega)
  change v.format.field b v.format.program (v.pht.pos+i*v.format.program.size) k = _
  rw [field_window _ _ _ _ _ inside (by rw [Nat.add_mul,Nat.one_mul] at endp; omega),window]; rfl

def extents (v : View) (wire : ByteArray) :=
  (Array.range v.segments.size).filterMap fun i =>
    let row := ph v wire i
    if row .kind == 2 then some (Span.mk (row .address) (row .fileSize)) else none

theorem elections (v : View) (b wire : ByteArray)
    (fields : ∀ i < v.segments.size, v.format.field b v.format.program (v.phBase i) = ph v wire i) :
    phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both = phtWorlds v (ph v wire) .both ∧
    v.dynamicExtents b v.pht.pos = extents v wire := by
  constructor
  · have eq := List.map_congr_left (l := List.range v.segments.size) (fun i hi => fields i (List.mem_range.mp hi))
    simp only [phtWorlds,eq]
  · exact SonameAllocation.planned_extents v b (ph v wire) fields

structure Plan (v : View) (wire : ByteArray) (layers : List LoadPages) where
  dynVA : Span
  dynamic : Span
  pool : Span
  addr : Nat
  rows : Rows
  dynBytes : ByteArray
  poolBytes : ByteArray
  unique : extents v wire = #[dynVA]
  length : dynVA.len / v.format.dynamic.size * v.format.dynamic.size = dynamic.len
  mappedDynamic : pageOrigin layers ⟨dynVA.pos,dynamic.len⟩ = some dynamic.pos
  mappedPool : pageOrigin layers ⟨addr,pool.len⟩ = some pool.pos
  multiple : dynamic.len % v.format.dynamic.size = 0
  room : rows.size < dynamic.len / v.format.dynamic.size
  active : ∀ i : Fin rows.size, rows[i].1 ≠ 0 ∧
    v.format.field dynBytes v.format.dynamic (i.val*v.format.dynamic.size) .tag = rows[i].1 ∧
    v.format.field dynBytes v.format.dynamic (i.val*v.format.dynamic.size) .value = rows[i].2
  stop : v.format.field dynBytes v.format.dynamic (rows.size*v.format.dynamic.size) .tag = 0
  address : dynamicValue rows 5 "runtime string-table coordinate" "missing tag" = .ok addr
  limit : dynamicValue rows 10 "runtime string-table coordinate" "missing tag" = .ok pool.len

theorem reopen (v : View) (b wire : ByteArray) (p : Plan v wire layers)
    (head : view b = .ok v)
    (pfit : v.pht.pos+v.pht.len ≤ b.size) (psize : v.segments.size*v.format.program.size ≤ v.pht.len)
    (pbytes : v.pht.bytes b = wire)
    (dfit : p.dynamic.pos+p.dynamic.len ≤ b.size) (dbytes : p.dynamic.bytes b = p.dynBytes)
    (sfit : p.pool.pos+p.pool.len ≤ b.size) (sbytes : p.pool.bytes b = p.poolBytes) :
    (do let w ← view b; w.mappedStringTable b layers w.pht.pos) = .ok (p.rows,p.addr,p.poolBytes) := by
  have ext := (elections v b wire (ph_fields v b wire pfit psize pbytes)).2.trans p.unique
  have fld (i : Nat) (h : i ≤ p.rows.size) (k : Slot) := by
    have bound := Nat.le_trans (Nat.mul_le_mul_right v.format.dynamic.size
      (show i+1 ≤ p.dynamic.len/v.format.dynamic.size by have := p.room; omega)) (Nat.div_mul_le_self ..)
    exact (field_window v.format b p.dynamic v.format.dynamic _ dfit
      (by simpa [Nat.add_mul] using bound) k).trans (congrArg (fun t => v.format.field t v.format.dynamic _ k) dbytes)
  have rs := DynamicRows.decode_rows v.format b p.dynamic p.rows (by simpa [Span.within] using dfit)
    p.multiple p.room (fun i => ⟨(p.active i).1,(fld _ (Nat.le_of_lt i.isLt) _).trans (p.active i).2.1,
      (fld _ (Nat.le_of_lt i.isLt) _).trans (p.active i).2.2⟩) ((fld _ (Nat.le_refl _) _).trans p.stop)
  have org (addr : Nat) (s : Span) (e : pageOrigin layers ⟨addr,s.len⟩ = some s.pos)
      (fit : s.pos+s.len ≤ b.size) : v.runtimeOrigin (some layers) b addr s.len = .ok s := by
    simp only [View.runtimeOrigin,e,need,decide_eq_true fit,if_true,pure_bind]; rfl
  have active : v.activeRuntimeRows b p.dynVA.pos p.dynVA.len (some layers) = .ok p.rows := by
    simp only [View.activeRuntimeRows,p.length,org _ _ p.mappedDynamic dfit,rs,bind_pure]
  have dy : v.mappedDynamic b layers v.pht.pos = .ok (p.dynVA.pos,p.rows) := by
    rw [View.mappedDynamic,ext]
    change (do return (p.dynVA.pos, ← v.activeRuntimeRows b p.dynVA.pos p.dynVA.len (some layers))) = _
    rw [active]; rfl
  have po : v.mappedPool b layers p.rows = .ok (p.addr,p.poolBytes) := by
    simp only [View.mappedPool,p.address,p.limit,Bind.bind,Except.bind,View.runtimeBytes,org _ _ p.mappedPool sfit,sbytes]; rfl
  simp only [head,View.mappedStringTable,dy,po,Bind.bind,Except.bind]; rfl
end Patchelf.Research.MappedWire
#print axioms Patchelf.Research.MappedWire.reopen
