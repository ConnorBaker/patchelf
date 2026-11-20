import PlacedSymbolChoice
import AppendedRemovalContext
namespace ElfDenotation.PlacedSymbolChoice
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat
variable {src : Buffer} {c : Context src} {text : Text} {extra : Ranges → Bool}

theorem Result.removal_details (r : Result c text extra) :
    ∃ selected : CommonRemoval.Plan r.target, CommonRemoval.qualify r.target = .ok selected ∧
      selected.writes = [(slot c.runtime,8)] := by
  let p := r.plan
  have g := p.resources
  have stages := p.inputs
  have eq := Except.ok.inj (c.inputRead.symm.trans stages.1)
  have target := p.result.after
  have raw := CommonRemoval.stages r.inputs
  have hd : runtimeHeader r.target = .ok (p.order,p.header) := by
    simpa only [eq,append] using raw.1
  have hp : readPrograms r.target p.order p.header = .ok p.programs := by
    simpa only [eq,append] using raw.2.1
  change runtime r.target = _ at target
  simp only [runtime,hd,hp,Bind.bind,Except.bind] at target
  have fit := (row_wire g.next).1
  change p.owner.offset.val+(p.payload.rows.length+1)*16+16 ≤ src.size at fit
  apply AppendedRemoval.plan_details (i:=r.index) (oldPool:=p.payload.pool) c
    (Bool.and_eq_true_iff.mp p.checked).1 (by simp [PlacedPoolChoice.writes,slot,eq]) r.frame r.inputs
  · simpa only [eq] using target
  · rfl
  · simpa only [eq] using List.all_eq_true.mp g.pathless
  · simpa only [eq] using g.nonzero
  · simpa only [eq] using Nat.lt_of_succ_lt g.capacity
  · exact g.headerFit
  · simpa only [eq,slot] using (show p.owner.offset.val+p.payload.rows.length*16+16 ≤ src.size by omega)
  · simpa only [eq,slot] using g.slotHeader
  · simpa only [eq,slot] using g.slotPht
  · simpa only [eq,slot] using g.slotPool
end ElfDenotation.PlacedSymbolChoice
