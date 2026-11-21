import TableProjection
import ProjectedSpellingPool
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded NeededReplacement

def demand (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def plannedView (src : ByteArray) (ws : Words) (valid : Licensed src ws []) :
    Except String {v // view (emit src ws) = .ok v} := do
  let h := poolCells src ws ⟨0,64⟩
  let ⟨large⟩ ← demand (64 ≤ src.size) "source header extent"
  let ⟨f,id⟩ ← marked (identify h)
  let fld := f.field h f.header 0
  let po := fld .phoff; let pn := fld .phnum; let ps := fld .phentsize
  let so := fld .shoff; let sn := fld .shnum; let ss := fld .shentsize
  let ⟨fit⟩ ← demand (po+pn*ps ≤ src.size ∧ so+sn*ss ≤ src.size ∧
    f.program.size ≤ ps ∧ f.sectionTable.size ≤ ss ∧ f.header.size ≤ 64) "source header table extent"
  let p := poolCells src ws ⟨po,pn*ps⟩
  let s := poolCells src ws ⟨so,sn*ss⟩
  let ⟨v,read⟩ ← marked (viewRows h p s src.size po so)
  have e := viewEncodedRows (emit src ws) h p s src.size po pn ps so sn ss f emit_size
    (poolCells_emitted (s := ⟨0,64⟩) valid large) id fit.2.2.2.2 large
    (poolCells_emitted (s := ⟨po,pn*ps⟩) valid fit.1)
    (poolCells_emitted (s := ⟨so,sn*ss⟩) valid fit.2.1) rfl rfl rfl rfl rfl rfl fit.2.2.1 fit.2.2.2.1
  return ⟨v,e.trans read⟩
#print axioms plannedView
end Patchelf.Elf.ClassView.DebugCapacityProof
