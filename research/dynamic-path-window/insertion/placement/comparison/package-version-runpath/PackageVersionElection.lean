import EagerRunpath
import VersionMeaningReplay
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles NameOnly.RuntimeCore RuntimeSymbolBindings
open SharedFormat SectionVersions

inductive Family where | need | definition
  deriving DecidableEq
def Family.tags : Family → Nat × Nat × Nat
  | .need => (0x6ffffffe,0x6fffffff,0x6ffffffe)
  | .definition => (0x6ffffffc,0x6ffffffd,0x6ffffffd)

structure Areas where
  table : Versions.Window
  count : Nat
  runtimePool : Versions.Window
  linkedPool : Versions.Window
  deriving DecidableEq

/-- The section provides a finite extent for the DT address. Its numeric link and DT_STRTAB
    elect their string pools independently. Count and backing agreement restrict this realization. -/
def elect (size : Nat) (programs : List Program) (rows : List Section)
    (kind : Nat) (addr num str strsz : Except String (Option Nat)) : Except String (Option Areas) := do
  let candidates := rows.filter fun r => field r .kind == kind
  match ← addr, ← num with
  | none,none =>
    require candidates.isEmpty "section-only GNU version table"
    return none
  | some address,some count =>
    let [row] := candidates.filter (fun r => field r .address == address)
      | throw "GNU version address lacks a unique matching section"
    let table : Versions.Window := ⟨field row .offset,field row .fileSize⟩
    require (0 < count && count == field row .info && 0 < table.size) "GNU version count or extent"
    RuntimeSymbolSelection.mappedAt size programs address table.size table.offset
    let some p := rows[field row .link]? | throw "GNU version string section index"
    let linked : Versions.Window := ⟨field p .offset,field p .fileSize⟩
    require (field p .kind == 3 && linked.offset+linked.size ≤ size) "GNU version linked string table"
    let some base ← str | throw "missing DT_STRTAB"
    let some width ← strsz | throw "missing DT_STRSZ"
    let offset ← mapped (segments programs) base width
    RuntimeSymbolSelection.mappedAt size programs base width offset
    return some ⟨table,count,⟨offset,width⟩,linked⟩
  | _,_ => throw "unpaired GNU version table/count"

def fromRows (size : Nat) (s : Input) (rows : List Section) (f : Family) :=
  elect size s.programs rows f.tags.2.2 (selector s.rows f.tags.1)
    (selector s.rows f.tags.2.1) (selector s.rows 5) (selector s.rows 10)

theorem fromRows_append (size : Nat) (s : Input) (rows : List Section) (f : Family) (i : Fin (256^8)) :
    fromRows size (append s i) rows f = fromRows size s rows f := by
  cases f <;> simp only [fromRows, Family.tags, selectors s i _ (by decide : (0x6ffffffe:Nat) ≠ 29),
    selectors s i _ (by decide : (0x6fffffff:Nat) ≠ 29), selectors s i _ (by decide : (0x6ffffffc:Nat) ≠ 29),
    selectors s i _ (by decide : (0x6ffffffd:Nat) ≠ 29), selectors s i 5 (by decide), selectors s i 10 (by decide)]
  all_goals rfl

end ElfDenotation.PackageVersions
