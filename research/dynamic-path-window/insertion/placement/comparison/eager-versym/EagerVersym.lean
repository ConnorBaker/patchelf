import TypedRuntimeRoles

namespace ElfDenotation.EagerVersym
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles

/-- Actual eager lookup of the version halfword before AArch64 relocation dispatch.
The second value excludes the VERSYM_HIDDEN bit, as in glibc's do-rel.h. -/
def versionAt (v : View src) (base : Nat) (r : Row .rela) : Except String (Nat × Nat) := do
  let ordinal := r.rawSymbol.toNat
  let slot ← mapExtent src v.programs (base + 2 * ordinal) 2
  let half ← ((readNatural v.order 2 slot.offset).run src).value
  return (ordinal,half &&& 0x7fff)

abbrev Values := List (Nat × Nat) × List (Nat × Nat)

/-- The phase is elected by the caller. Separate, optional RELA roles share
the same source-rooted decoder with the RUNPATH writer's relocation plan. -/
def observeView (v : View src) : Except String (Option Values) := do
  let count := (← selector v.entries 0x6ffffff9).getD 0
  let main := v.main.toList.flatMap (·.rows)
  let plt := v.plt.toList.flatMap (·.rows)
  require (count ≤ main.length && (main.take count).all (·.typeCode == 1027))
    "DT_RELACOUNT must designate a relative prefix"
  if let some m := v.main then
    require (m.extent.address != 0) "zero DT_RELA outside eager profile"
    if let some p := v.plt then
      require (m.extent.address + m.extent.size ≤ p.extent.address ||
        p.extent.address + p.extent.size ≤ m.extent.address) "overlapping eager relocation roles"
  require ((main ++ plt).all (·.typeCode != 1032)) "IRELATIVE second pass outside eager profile"
  let some address ← selector v.entries 0x6ffffff0 | return none
  return some (← (main.drop count).mapM (versionAt v address), ← plt.mapM (versionAt v address))

def observe (src : Buffer) : Except String (Option Values) := do
  observeView (← RuntimeRoles.capture src)

theorem observe_of_capture (h : RuntimeRoles.capture src = .ok v) :
    observe src = observeView v := by
  simp [observe,h,Bind.bind,Except.bind]

end ElfDenotation.EagerVersym
