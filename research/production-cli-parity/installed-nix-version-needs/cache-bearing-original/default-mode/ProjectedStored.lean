import ProjectedRead
open Patchelf Patchelf.Elf ClassView StoredNeeded StoredRunpath ResolutionCache.Projection
namespace OrdinaryFitting
private def projectedRow (src : ByteArray) (ws : Words) (h : Header) (i : Nat) : Row :=
  (index h.v.format (window src ws (h.field i .tag)),index h.v.format (window src ws (h.field i .value)))

private theorem rows_projected (valid : Licensed src ws []) (h : Header) :
    h.rows (emit src ws) = active (projectedRow src ws h) 0 h.capacity := by
  have row : h.row (emit src ws) = projectedRow src ws h := by
    funext i
    simp only [Header.row,scalarAt,projectedRow,window_eq valid]
  simp only [Header.rows,row]

structure StoredAbsence (b text : ByteArray) : Prop where
  first : ∀ v, (setWithCapacity v b text).toOption = none
  same : samePath b text = false

private theorem capacity_denied (ok : StoredRunpath.read b = .ok (r,ss)) (no : capacityGates b r=false) :
    ∃ why, capacityPlan b=.error why := by
  cases cap : capacityPlan b with
  | error why => exact ⟨why,rfl⟩
  | ok plan =>
    have ident : r = plan.original := congrArg Prod.fst (Except.ok.inj (ok.symm.trans plan.source))
    have yes := plan.gates
    rw [←ident,no] at yes
    exact False.elim (Bool.noConfusion yes)

set_option maxHeartbeats 1000000 in
def storedFrom (src text : ByteArray) (ws : Words) (valid : Licensed src ws []) :
    Except String (PLift (StoredAbsence (emit src ws) text)) := do
  let probe := headFrom src ws valid
  let ⟨(h,ss),seen⟩ ← marked probe.result
  let ⟨rows,found⟩ ← marked (active (projectedRow src ws h) 0 h.capacity)
  let ⟨sym,symbol⟩ ← marked (h.symbol src.size rows)
  let pool := h.commonPool rows
  let ⟨license⟩ ← Research.Soname.demand (Licensed src ws [sym.file,pool]) "changed stored symbol or pool"
  let ⟨ns,namesHit⟩ ← marked (names h.v.format (sym.file.bytes src) (pool.bytes src))
  let ⟨refs,strings⟩ ← marked (refStrings (pool.bytes src) rows.toArray)
  let ⟨gate⟩ ← Research.Soname.demand (rows.any (fun r => r.1==15 || r.1==29)=true ∧
    (refs.filter (fun r => pathTag r.1) == #[(29,text)])=false) "stored role already satisfied or absent"
  let r : Read := ⟨h,rows,sym,ns⟩
  have head : (header src.size).run (emit src ws)=.ok (h,ss) :=
    (headFrom_actual valid ▸ probe.sound).trans seen
  have hr := (rows_projected valid h).trans found
  have p := emit_read (s:=pool) license (by simp)
  have y := emit_read (s:=sym.file) license (by simp)
  have readOK : read (emit src ws)=.ok (r,ss) := by
    dsimp [pool] at p namesHit
    simp [StoredRunpath.read,head,hr,symbol,y,p,namesHit,r,bind,Except.bind,pure,Except.pure]
  have no : capacityGates (emit src ws) r=false := by simp [capacityGates,r,gate.1]
  return ⟨by
    obtain ⟨why,bad⟩ := capacity_denied readOK no
    exact ⟨fun v => by rw [populated v r readOK gate.1 bad]; rfl,by
      dsimp [pool] at p strings
      simp [samePath,StoredRunpath.observe,readOK,r,p,strings,gate.2,bind,Except.bind,pure,Except.pure,Except.toOption]⟩⟩
end OrdinaryFitting
