import Check
import Source
import PathPhase
open Patchelf Elf CLI ClassView StoredNeeded
#eval do
  let src ← IO.FS.readBinFile "../pkg/one"
  let v ← IO.ofExcept (view src)
  let x := "$ORIGIN/a".toUTF8
  let some ls := v.i386Pages src | throw <| IO.userError "no pages"
  let os ← IO.ofExcept (v.i386ProgramRoles src ls)
  for o in os do let _ ← IO.ofExcept (Mixed.sourceRole src Mixed.names v ls o)
  let _ ← IO.ofExcept (Mixed.sameRunpath src x)
  IO.println s!"{os.length} original roles qualify; default SET is identity for every page/keep"
  let showState := fun (r : Except String ByteArray) => match r with
    | .ok b => if b==src then "same" else "changed"
    | .error why => why
  IO.println s!"Stored set: {showState (StoredRunpath.setWithCapacity v src x)}; samePath: {StoredRunpath.samePath src x}; class: {showState (setClassPath src x false none 4096 false)}"
  match StoredRunpath.read src with
  | .ok _ => IO.println "StoredRunpath.read success"
  | .error why => IO.println s!"StoredRunpath.read error {why}"
  IO.println s!"nominal bytes: {showState (NeededReplacement.foreignStored src Mixed.names)}"

#eval do
  let src ← IO.FS.readBinFile "../pkg/one"
  let some s ← IO.ofExcept (MappedRequirements.elect src) | throw <| IO.userError "missing original roles"
  let actual ← IO.FS.readBinFile "../default-a"
  let obs ← IO.ofExcept (interpret src)
  let ps := Mixed.names
  let showState := fun (r : Except String ByteArray) => match r with
    | .ok b => if b==actual then "matches output" else "different"
    | .error why => why
  let attempt := fun o => do
    let b ← o
    NeededReplacement.retainForeignOperands src b
    NeededReplacement.finishWith src b (some s) ps
  IO.println s!"stored: {showState (attempt (NeededReplacement.foreignStored src ps))}"
  let fit := do
    let b ← replaceSlot src "VER_2".toUTF8 false 4096 (some "libchoice.so".toUTF8)
    NeededReplacement.checkObservation true (obs.1.map (action ps),obs.2) b
    let t ← NeededReplacement.finishWith src b (some s) ps
    NeededReplacement.retainForeignOperands src t
    return t
  IO.println s!"fit: {showState fit}, stored occurrence: {showState (NeededReplacement.replaceStoredOccurrences src ps s obs)}, spelling: {showState (NeededReplacement.originalSpelling src ps s obs)}"
