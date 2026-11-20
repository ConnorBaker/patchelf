import RelocationPublic
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore RuntimeSymbolBindings
set_option linter.concreteInstances false
variable [QueryPolicy]

/-- Eliminate either existing RUNPATH writer into an observation of its actual emitted bytes. -/
theorem setWith_observation {src : Buffer} {text : Text}
    {result : SymbolRunpathChoice.Result src text} {extra : Plan src → List (Nat × Nat) → Bool} {P : Buffer → Prop}
    (keep : ∀ (p : Plan src) (idx : Fin (256^8)) (writes : List (Nat × Nat)) {dst : Buffer},
      readInput dst = .ok (append p.input idx) → clear p writes = true →
      extra p writes = true → SymbolRunpathChoice.Framed src dst writes → P dst)
    (ran : setWith src text extra = .ok result) : Effect src result.target text ∧ P result.target := by
  obtain ⟨p,c,hs|hf⟩ := RelocationNames.selected_branch ran
  all_goals
    have observed := RelocationNames.observe_plan p
    refine ⟨⟨result.effect,_,observed,(RelocationNames.setWith_retains ran).trans observed⟩,?_⟩
    have eqInputs := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  · obtain ⟨idx,fr,read⟩ := RelocationNames.stored_framed c hs.1
    rw [eqInputs] at fr read
    exact keep p idx _ read hs.2.2 hs.2.1 fr
  · obtain ⟨idx,pool,old,fr,read⟩ := RelocationNames.fresh_framed c hf.1
    rw [eqInputs] at old fr read
    have coords := RelocationNames.symbols_pool p.input pool p.symbolsRead old
    have ranges : RelocationNames.freshRanges p text = SymbolRunpathChoice.freshWrites p.input pool text := by
      simp only [RelocationNames.freshRanges,SymbolRunpathChoice.freshWrites,
        SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,coords.1,coords.2]
    rw [←ranges] at fr
    exact keep p idx _ read hf.2.2 hf.2.1 fr
end ElfDenotation.RelocationNames
