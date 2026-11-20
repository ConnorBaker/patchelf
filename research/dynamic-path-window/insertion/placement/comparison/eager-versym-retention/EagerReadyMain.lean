import EagerRunpath
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open RuntimeTrailingRemoval
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

/-- An explicit source branch can supply the actual Ready used by useful, before any writer. -/
def sourceReady (src : Buffer) (text : Text) (useFresh : Bool) : Except String (EagerVersym.Ready src text) := do
  let p ← RelocationNames.prepare src
  let c ← SymbolRunpathChoice.capture src
  if !useFresh then
    let s ← PoolSlot.prepare src text
    let w := RelocationNames.storedRanges p
    let ⟨original⟩ ← PoolSlot.checkFact (SymbolRunpathChoice.clear c (SymbolRunpathChoice.storedWrites c.runtime) = true) "stored source"
    let ⟨both⟩ ← PoolSlot.checkFact ((EagerVersym.permits p.roles w && RelocationNames.clear p w) = true) "stored observer"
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
    let ⟨both⟩ ← PoolSlot.checkFact ((EagerVersym.permits p.roles w && RelocationNames.clear p w) = true) "fresh observer"
    return ⟨p,c,.inr ⟨⟨o,h,programs,payload,owner,last,hh,ps,decoded,selected,resources,original⟩,both⟩⟩
  | _ => throw "expected one runtime DYNAMIC"

def main (args : List String) : IO Unit := do
  let [kind,file,value] := args | throw (IO.userError "stored|fresh INPUT TEXT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let text := value.toUTF8.data.toList
  if good : ∀ b ∈ text, b ≠ 0 then
    if kind != "stored" && kind != "fresh" then throw (IO.userError "unknown source branch")
    let _ ← IO.ofExcept (sourceReady src ⟨text,good⟩ (kind=="fresh"))
    IO.println "source Ready"
  else throw (IO.userError "embedded NUL")
