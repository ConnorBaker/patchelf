import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
namespace PreparedOrdinary
attribute [local irreducible] FlagArgs.pathValue FlagArgs.has PathOccurrences.evidence MappedPathSet.hasRequestRole
  ClassView.pathNameSource PathOccurrences.checkCounted ClassView.PathVersionNeeds.checkAfter
  MappedPathSet.initialObjectsAt PathOccurrences.goal MappedPathSet.retainObjectValues
  ClassView.symbolVersionSource renameNamesGoal renamedSymbols parse


/-- The registered interpretation can be prepared from source acquisition,
    requested action and role membership alone. -/
theorem registered {a : FlagArgs} {o : Options} {src raw : ByteArray} {s : PathNameSource}
    (path : a.pathValue "--set-rpath" = some raw)
    (bare : (a.has "--remove-rpath" || a.has "--shrink-rpath" || (a.pathValue "--add-rpath").isSome) = false)
    (found : PathOccurrences.evidence src raw o.forceRpath = .ok (.registered (some s)))
    (role : MappedPathSet.hasRequestRole s raw = true) :
    ∃ check, setInterpretation a o src = .ok check := by
  simp only [setInterpretation,path,bare,found,Bool.false_eq_true,ite_false]
  change ∃ f : ByteArray → Option ReachedSet → Except String Unit,
    (if MappedPathSet.hasRequestRole s raw then Except.ok _ else Except.error (_ : String)) = Except.ok f
  rw [role]
  exact ⟨_,rfl⟩

theorem validFromParsed {out : ByteArray} {p : ParsedElf} (parsed : parse out = .ok p) :
    validateBytes out = (declaredSectionSupport out p.elf >>= fun s =>
      validateLayoutWithSupport p.elf p.isValid s false) := by
  simp only [validateBytes,parsed]

end PreparedOrdinary
