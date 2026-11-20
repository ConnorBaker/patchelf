import RemovalPlans
import CommonRemovedObservation
namespace ElfDenotation.CommonRemoval
open Growth LocalRoles RoleCore SharedDocument DirectBoundary NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat

private theorem trailing_effect (c : SymbolRunpathChoice.Context src)
    (de : decode owners src c.runtime.order c.runtime.programs = .ok p)
    (g : Resources src c.runtime.header c.runtime.owner p kept last)
    (clear : SymbolRunpathChoice.clear c (lastWrites c kept) = true) :
    ∃ dst, RuntimeTrailingRemoval.remove src = .ok dst ∧ Effect src dst := by
  obtain ⟨head,ps,chosen,dy⟩ := stages c.inputRead
  obtain ⟨dst,output,sz,old,new,frame⟩ := remove_useful head ps de chosen g
  obtain ⟨hd,pr⟩ := headerTables c.inputRead sz g.headerFits g.header g.pht frame
  have rows := Except.ok.inj ((decode_sound owners de).1.symm.trans dy)
  exact ⟨dst,output,finish c clear ⟨sz,fun i outside => frame i (outside _ (List.mem_singleton_self _))⟩
    (input_of_runtime c.inputRead hd pr rows new) old new⟩

inductive Policy | trailing | leading deriving Repr
structure Result (src : Buffer) where
  target : Buffer
  policy : Policy
  effect : Effect src target

def realize {src : Buffer} : Plan src → Result src
  | .trailing c _ _ _ de g clear =>
    match output : RuntimeTrailingRemoval.remove src with
    | .error _ => False.elim (by obtain ⟨_,eq,_⟩ := trailing_effect c de g clear; simp [output] at eq)
    | .ok dst => ⟨dst,.trailing,by
      obtain ⟨_,eq,eff⟩ := trailing_effect c de g clear
      cases eq.symm.trans output
      exact eff⟩
  | .leading c b _ _ _ g clear => ⟨leadOutput b g,.leading,by
    obtain ⟨input,fresh,old,new,frame⟩ := lead_reads b g
    have coords := Except.ok.inj (c.inputRead.symm.trans input)
    exact finish c clear frame (coords ▸ fresh) old new⟩

def remove (src : Buffer) : Except String (Result src) := realize <$> qualify src

/-- Applicability is an existing source interpretation and placement resources; discovery is complete on it. -/
theorem useful (plan : Plan src) : ∃ r, remove src = .ok r ∧ Effect src r.target := by
  obtain ⟨q,hq⟩ := qualify_of_plan plan
  exact ⟨realize q,by simp [remove,hq],(realize q).effect⟩
end ElfDenotation.CommonRemoval
