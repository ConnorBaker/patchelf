import RelocationDemandFrame
import RelocationCaptureFrame
namespace ElfDenotation.RelocationNames
-- The observation policy is intentionally an implicit module-wide parameter.
set_option linter.concreteInstances false
variable [QueryPolicy]
open Growth Growth.FormatSpec LocalRoles RoleCore RuntimeSymbolBindings TypedRelocations

omit [QueryPolicy] in
theorem supported_append (input : Input) (idx : Fin (256^8)) :
    supported (append input idx).rows = supported input.rows := by
  change supported (input.rows ++ [RuntimeSlot.pathRow idx]) = _
  unfold supported
  rw [List.all_append]
  change (_ && true) = _
  exact Bool.and_true _

theorem observe_from_reads (input : Input)
    (main : Option (RuntimeRoles.Range file input.order input.programs .main))
    (plt : Option (RuntimeRoles.Range file input.order input.programs .plt))
    (inputRead : readInput file = .ok input)
    (roles : RuntimeRoles.discover file input.order input.programs input.rows = .ok (main,plt))
    (profile : supported input.rows = true)
    (symRead : symbols file input = .ok sym)
    (mainRead : readDemands file input sym (optionRows main) = .ok ms)
    (pltRead : readDemands file input sym (optionRows plt) = .ok ps) :
    observe file = .ok (names ms,names ps) := by
  have captured := capture_from_input inputRead roles
  simp only [observe,captured,Bind.bind,Except.bind]
  change (do
    require (supported input.rows) "REL/RELR/packed relocations outside supported profile"
    let i ← readInput file
    let s ← symbols file i
    let m ← readDemands file i s (optionRows main)
    let p ← readDemands file i s (optionRows plt)
    pure (names m,names p)) = _
  simp only [profile,require,↓reduceIte,inputRead,symRead,mainRead,pltRead,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem observe_frame (input : Input) (idx : Fin (256^8))
    (main : Option (RuntimeRoles.Range src input.order input.programs .main))
    (plt : Option (RuntimeRoles.Range src input.order input.programs .plt))
    (targetInput : readInput dst = .ok (append input idx))
    (roles : RuntimeRoles.discover src input.order input.programs input.rows = .ok (main,plt))
    (profile : supported input.rows = true)
    (symRead : symbols src input = .ok sym)
    (poolFits : sym.offset+sym.size ≤ src.size)
    (mainRead : readDemands src input sym (optionRows main) = .ok ms)
    (pltRead : readDemands src input sym (optionRows plt) = .ok ps)
    (mainClear : ∀ r, main=some r → ∀ i : Fin r.extent.size,
      dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val))
    (pltClear : ∀ r, plt=some r → ∀ i : Fin r.extent.size,
      dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val))
    (msClear : demandsClear sym ms writes=true)
    (psClear : demandsClear sym ps writes=true)
    (frame : SymbolRunpathChoice.Framed src dst writes) :
    observe dst = .ok (names ms,names ps) := by
  obtain ⟨fm,fp,read,em,ep⟩ := discover_frame input idx main plt roles frame.1 mainClear pltClear
  apply observe_from_reads (append input idx) fm fp targetInput read
  · rw [supported_append];exact profile
  · exact symbols_append input idx frame.1 symRead
  · exact (congrArg (fun rows : List (TypedRelocations.Row .rela) =>
      readDemands dst (append input idx) sym rows) em).trans
      (readDemands_frame input sym mainRead poolFits msClear frame idx)
  · exact (congrArg (fun rows : List (TypedRelocations.Row .rela) =>
      readDemands dst (append input idx) sym rows) ep).trans
      (readDemands_frame input sym pltRead poolFits psClear frame idx)
end ElfDenotation.RelocationNames
