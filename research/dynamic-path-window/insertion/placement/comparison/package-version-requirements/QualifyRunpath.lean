import RelocationUseful
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open RuntimeTrailingRemoval
namespace ElfDenotation.RelocationNames
set_option linter.concreteInstances false
variable [QueryPolicy]

/-- An explicit source branch can supply the actual Ready used by useful, before any writer. -/
def qualifyWith (src : Buffer) (extra : Plan src → List (Nat × Nat) → Bool) (text : Text) (useFresh : Bool) : Except String (Ready src text extra) := do
  let p ← RelocationNames.prepare src
  let c ← SymbolRunpathChoice.capture src
  if !useFresh then
    let s ← PoolSlot.prepare src text
    let w := RelocationNames.storedRanges p
    let ⟨original⟩ ← PoolSlot.checkFact (SymbolRunpathChoice.clear c (SymbolRunpathChoice.storedWrites c.runtime) = true) "stored source"
    let ⟨both⟩ ← PoolSlot.checkFact ((extra p w && RelocationNames.clear p w) = true) "stored observer"
    return ⟨p,c,.inl ⟨⟨⟨s.before,s.slots.next,s.slots.got,s.code.index,s.source,s.slots.room,s.code.denotes⟩,original⟩,both⟩⟩
  let ⟨(o,h),hh⟩ ← MonadAttach.attach (runtimeHeader src)
  let ⟨programs,ps⟩ ← MonadAttach.attach (readPrograms src o h)
  let ⟨payload,decoded⟩ ← MonadAttach.attach (SharedDynamicFormat.decode owners src o programs)
  match selected : programs.filter (fun r => r.kind.val==2) with
  | [owner] => do
    let next := ((Schema.readRow o (dynamic .elf64) (owner.offset.val+(payload.rows.length+1)*16)).run src).value
    let ⟨last,read⟩ ← MonadAttach.attach next
    let check : Except String (PLift (SingleSourceNewText.Resources src o h payload owner text last)) := by
      letI : Decidable (next = .ok last) := isTrue read
      exact PoolSlot.checkFact _ "fresh resources"
    let ⟨resources⟩ ← check
    let ⟨original⟩ ← PoolSlot.checkFact (SymbolRunpathChoice.clear c (SymbolRunpathChoice.freshWrites c.runtime payload.pool text) = true) "fresh source"
    let w := RelocationNames.freshRanges p text
    let ⟨both⟩ ← PoolSlot.checkFact ((extra p w && RelocationNames.clear p w) = true) "fresh observer"
    return ⟨p,c,.inr ⟨⟨o,h,programs,payload,owner,last,hh,ps,decoded,selected,resources,original⟩,both⟩⟩
  | _ => throw "expected one runtime DYNAMIC"
end ElfDenotation.RelocationNames
