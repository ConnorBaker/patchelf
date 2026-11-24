namespace FitPath
def priorStage (s : Stage src req) : FormerFitPath.Stage src req :=
  ⟨s.v,s.rs,s.support,s.clean,s.tags,s.input,s.references,s.program,s.reads,s.retired,s.uncached,s.permitted,(s.fits ▸ s.assigned),s.size⟩

private theorem sameStage (a : NameAssignment src req false) (pr : hasProgram (Image.ps a.v) = true) :
    (select src req).map priorStage = FormerFitPath.select src req := by
  have computed := Wheel.assignment_complete a pr
  obtain ⟨v,rs,support,clean,pool,tags,hi,hr,hs,hc,hq⟩ := a
  simp only [select,FormerFitPath.select,computed,witness_ok hi,witness_ok hr,witness_ok hs,witness_ok hc,
    witness_ok hq,Except.toOption,bind,Option.bind,Option.map]
  change hasProgram (Image.ps v) = true at pr
  by_cases e : pool = emit (Image.pool v) clean <;>
    by_cases e' : cacheMarker src = false ∧ Header.preserves src support.2 tags = true ∧ (emit (Image.pool v) clean).size = (Image.pool v).size <;>
    simp [verified,pr,e,e',priorStage]

theorem allStages (src : ByteArray) (req : Request) :
    (select src req).map priorStage = FormerFitPath.select src req := by
  by_cases h : ∃ a : NameAssignment src req false, hasProgram (Image.ps a.v) = true
  · obtain ⟨a,pr⟩ := h; exact sameStage a pr
  · cases n : select src req with
    | some s => exact False.elim (h ⟨s.toNameAssignment,s.program⟩)
    | none =>
      cases o : FormerFitPath.select src req with
      | none => rfl
      | some s =>
        exact False.elim (h ⟨⟨s.v,s.rs,s.support,s.clean,_,s.tags,s.input,s.references,s.reads,s.retired,s.indexes⟩,s.program⟩)
#print axioms allStages
end FitPath
