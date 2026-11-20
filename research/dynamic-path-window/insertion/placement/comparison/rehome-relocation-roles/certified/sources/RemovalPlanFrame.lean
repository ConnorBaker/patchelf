import StableRemoval
namespace ElfDenotation.CommonRemoval
open Growth LocalRoles RuntimeSymbolBindings NameOnly.RuntimeCore
open RuntimeTrailingRemoval SharedDynamicFormat

def Plan.writes : Plan src → SymbolRunpathChoice.Ranges
  | .leading _ before .. => firstWrites before
  | .trailing ctx _ kept .. => lastWrites ctx kept

theorem actual_frame (plan : Plan src) (read : readInput src = .ok s) :
    readInput (realize plan).target = .ok (updated s) ∧
      SymbolRunpathChoice.Framed src (realize plan).target plan.writes := by
  cases plan with
  | leading c b first tail source g clear =>
    obtain ⟨input,out,_,_,frame⟩ := lead_reads b g
    cases Except.ok.inj (input.symm.trans read)
    exact ⟨out,frame⟩
  | trailing c p kept last de g clear =>
    cases Except.ok.inj (c.inputRead.symm.trans read)
    obtain ⟨head,ps,chosen,dy⟩ := stages c.inputRead
    obtain ⟨dst,output,sz,_,new,frame⟩ := remove_useful head ps de chosen g
    have out : (realize (.trailing c p kept last de g clear)).target = dst := by
      simp only [realize]
      split <;> rename_i h
      · simp [h] at output
      · exact Except.ok.inj (h.symm.trans output)
    rw [out]
    obtain ⟨hd,pr⟩ := headerTables c.inputRead sz g.headerFits g.header g.pht frame
    have rows := Except.ok.inj ((decode_sound owners de).1.symm.trans dy)
    exact ⟨input_of_runtime c.inputRead hd pr rows new,sz,fun i outside => frame i (outside _ (List.mem_singleton_self _))⟩
end ElfDenotation.CommonRemoval
