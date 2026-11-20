import TypedRuntimeRoles

namespace ElfDenotation.EagerVersym
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles

/-- Actual eager lookup of the version halfword before AArch64 relocation dispatch.
The second value excludes the VERSYM_HIDDEN bit, as in glibc's do-rel.h. -/
def readVersion (src : Buffer) (order : ByteOrder) (programs : List Program) (base : Nat) (r : Row .rela) : Except String (Nat × Nat) := do
  let ordinal := r.rawSymbol.toNat
  let slot ← mapExtent src programs (base + 2 * ordinal) 2
  let half ← ((readNatural order 2 slot.offset).run src).value
  return (ordinal,half &&& 0x7fff)

def versionAt (v : View src) := readVersion src v.order v.programs

abbrev Values := List (Nat × Nat) × List (Nat × Nat)

/-- The phase is elected by the caller. Separate, optional RELA roles share
the same source-rooted decoder with the RUNPATH writer's relocation plan. -/
abbrev RoleData := Nat × Nat × List (Row .rela)

def roleData (r : Option (RuntimeRoles.Range src order programs role)) : Option RoleData :=
  r.map fun x => (x.extent.address,x.extent.size,x.rows)

abbrev Queries := Option (Nat × List (Row .rela) × List (Row .rela))

def schedule (countRead versionRead : Except String (Option Nat))
    (m p : Option RoleData) : Except String Queries := do
  let count := (← countRead).getD 0
  let main := m.toList.flatMap (·.2.2)
  let plt := p.toList.flatMap (·.2.2)
  require (count ≤ main.length && (main.take count).all (·.typeCode == 1027))
    "DT_RELACOUNT must designate a relative prefix"
  if let some m := m then
    require (m.1 != 0) "zero DT_RELA outside eager profile"
    if let some p := p then
      require (m.1 + m.2.1 ≤ p.1 || p.1 + p.2.1 ≤ m.1) "overlapping eager relocation roles"
  require ((main ++ plt).all (·.typeCode != 1032)) "IRELATIVE second pass outside eager profile"
  let some address ← versionRead | return none
  return some (address,main.drop count,plt)

def queries (v : View src) := schedule (selector v.entries 0x6ffffff9)
  (selector v.entries 0x6ffffff0) (roleData v.main) (roleData v.plt)

def observeView (v : View src) : Except String (Option Values) := do
  let some (address,main,plt) ← queries v | return none
  return some (← main.mapM (versionAt v address), ← plt.mapM (versionAt v address))

def observe (src : Buffer) : Except String (Option Values) := do
  observeView (← RuntimeRoles.capture src)

theorem observe_of_capture (h : RuntimeRoles.capture src = .ok v) :
    observe src = observeView v := by
  simp [observe,h,Bind.bind,Except.bind]

end ElfDenotation.EagerVersym
