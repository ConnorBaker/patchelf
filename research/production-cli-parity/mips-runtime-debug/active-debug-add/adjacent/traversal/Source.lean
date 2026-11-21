import Rows
import CapacityInclusion
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded NeededReplacement
deriving instance DecidableEq for Format
deriving instance DecidableEq for Span

def heading (dst : ByteArray) : Except String (Array (Nat × Nat)) := do
  let v ← view dst
  let d ← v.section dst ".dynamic"
  v.format.rows dst d.file

def namedAt (src : ByteArray) (ws : Words) (v : View) (lic : Licensed src ws []) :
    Except String {d // v.section (emit src ws) ".dynamic" = .ok d} := do
  let ⟨ns,index⟩ ← stored (v.sections[v.names]?)
  let ⟨kind⟩ ← demand (ns.kind = 3) "missing section-name table"
  let ⟨fit⟩ ← demand (ns.file.pos+ns.file.len ≤ src.size) "section-name extent"
  let names : StringTable := ⟨poolCells src ws ns.file⟩
  let ⟨d,sel⟩ ← stored (v.sections.find? fun s => names.lookup s.name == some ".dynamic".toUTF8)
  return ⟨d,by simp only [View.section,index,kind,beq_self_eq_true,ite_true,pure_bind,
      poolCells_emitted lic fit]; rw [show (v.sections.find? fun s => (StringTable.mk (poolCells src ws ns.file)).lookup s.name == some ".dynamic".toUTF8) = some d from sel]; rfl⟩

structure Source (src : ByteArray) where
  v : View
  out : ByteArray
  target : View
  rows : Array (Nat × Nat)
  before : view src = .ok v
  after : view out = .ok target
  add : addMipsDebugTag src = .ok out
  sourceRows : heading src = .ok rows
  active : heading out = .ok (ordered v.format rows)

def capacitySource (src : ByteArray) : Except String (Source src) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨old,hr⟩ ← marked (v.format.rows src dyn.file)
  let ⟨worlds,hw⟩ ← marked (v.debugTables src dyn)
  let ⟨absent⟩ ← demand (activeDebug old = false) "active debugger entry exists"
  let ⟨mapped⟩ ← demand (worlds.all (fun r => r.2.all (fun (seen,shared) => !seen && shared)) = true) "different tables"
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ⟨size⟩ ← demand (dyn.file.len = (old.size+1)*v.format.dynamic.size) "requires one terminator"
  let ⟨(area,hdr,ss),hroom⟩ ← marked (v.debugRoom src dyn pool)
  let ⟨ws,hwords⟩ ← marked (v.format.placeRow src area old none 21 0 hdr)
  let ⟨hlic⟩ ← demand (Licensed src ws ss) "conflicting emitted claims"
  let empty : Licensed src ws [] := ⟨hlic.1,by simp⟩
  let ⟨t,hview⟩ ← plannedView src ws empty
  let ⟨d,hname⟩ ← namedAt src ws t empty
  let ⟨origins⟩ ← demand (t.format = v.format ∧ d.file = area) "different linked origin"
  let ⟨tape⟩ ← originalTape src ws v.format area dyn.file old hr hwords size (wideShape v dyn pool hroom) empty
  return ⟨v,emit src ws,t,old,hv,hview,by
    simp [addMipsDebugTag,hv,hd,hr,hw,absent,mapped,need,hp,size,hroom,hwords,
      DynamicRows.write_useful hlic,bind,Except.bind,pure,Except.pure],
    by simp [heading,hv,hd,hr,bind,Except.bind],
    by simp [heading,hview,hname,origins.1,origins.2,tape,bind,Except.bind]⟩
#print axioms capacitySource
end Patchelf.Elf.ClassView.DebugCapacityProof
