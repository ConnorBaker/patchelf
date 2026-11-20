import RelocationChoice
import RuntimeSymbolBranches
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings SymbolRunpathChoice
open NameOnly.RuntimeCore

theorem stored_framed (c : Context src) (hit : SymbolRunpathChoice.stored c text = .ok result) :
    ∃ idx, Framed src result.target (storedWrites c.runtime) ∧
      readInput result.target = .ok (append c.runtime idx) := by
  unfold SymbolRunpathChoice.stored at hit
  cases attached : MonadAttach.attach (PoolSlot.prepare src text) with
  | error err => simp only [attached,Bind.bind,Except.bind] at hit; contradiction
  | ok ap =>
    obtain ⟨p,prepared⟩ := ap
    simp only [attached,Bind.bind,Except.bind] at hit
    split at hit
    · simp only [Pure.pure,Except.pure] at hit
      have targetEq := congrArg SymbolRunpathChoice.Result.target (Except.ok.inj hit)
      rw [←targetEq]
      have inputs := storedInputs p
      have same := Except.ok.inj (c.inputRead.symm.trans inputs.1)
      refine ⟨p.code.index,?_,?_⟩
      · change Framed src (PoolSlot.emit p.before .runpath p.code.index) (storedWrites c.runtime)
        refine ⟨by simp [PoolSlot.emit,TrailingReactivation.fill,ScheduleMaterialization.eagerBuffer_eq],?_⟩
        intro i away
        apply DirectSlot.fillOutside
        have row := away (slot c.runtime,16) (by simp [storedWrites])
        simpa only [same,slot,ofBoundary,StrippedRemoval.position] using row
      · change readInput (PoolSlot.emit p.before .runpath p.code.index) = _
        simpa only [same] using inputs.2
    · contradiction

open SingleSourceNewText in
theorem fresh_framed (c : Context src) (hit : SymbolRunpathChoice.fresh c text = .ok result) :
    ∃ idx pool,
      SharedDynamicFormat.decodePool RuntimeTrailingRemoval.owners src c.runtime.programs c.runtime.rows = .ok pool ∧
      Framed src result.target (freshWrites c.runtime pool text) ∧
      readInput result.target = .ok (append c.runtime idx) := by
  unfold SymbolRunpathChoice.fresh at hit
  cases attached : MonadAttach.attach (SingleSourceNewText.run src text) with
  | error err => simp only [attached,Bind.bind,Except.bind] at hit; contradiction
  | ok ax =>
    obtain ⟨x,ran⟩ := ax
    simp only [attached,Bind.bind,Except.bind] at hit
    split at hit
    · simp only [Pure.pure,Except.pure] at hit
      have targetEq := congrArg SymbolRunpathChoice.Result.target (Except.ok.inj hit)
      rw [←targetEq]
      obtain ⟨o,h,ps,payload,owner,last,hh,hp,hd,ho,g⟩ := x.admitted
      have built := run_realize hh hp hd ho g
      obtain rfl := Except.ok.inj (ran.symm.trans built)
      have inputs := freshInputs hh hp hd ho g
      have same := Except.ok.inj (c.inputRead.symm.trans inputs.1)
      refine ⟨⟨_,g.index⟩,payload.pool,?_,?_,?_⟩
      · simpa only [same] using (SharedDynamicFormat.decode_sound RuntimeTrailingRemoval.owners hd).2.1
      · change Framed src (realize hh hp hd ho g).target (freshWrites c.runtime payload.pool text)
        refine ⟨rfl,?_⟩
        intro i away
        have txt := away (textPosition payload.pool text,text.val.length+1) (by simp [freshWrites])
        have row := away (slot c.runtime,16) (by simp [freshWrites,storedWrites])
        apply (writes_frame hh hp hd ho g i _ _).2
        · simpa [Nat.add_assoc] using txt
        · simpa [slot,same] using row
      · change readInput (realize hh hp hd ho g).target = _
        simpa only [same] using inputs.2
    · contradiction
end ElfDenotation.RelocationNames
