import Patchelf.Elf.NeededSpelling
open Patchelf Elf CLI ClassView StoredNeeded
def main (args : List String) : IO Unit := do
  let [source,target,name] := args | throw (IO.userError "source target new-provider")
  let src ← IO.FS.readBinFile source
  let some s ← IO.ofExcept (MappedRequirements.elect src) | throw <| IO.userError "no role"
  let actual ← IO.FS.readBinFile target
  let ps := [("libchoice.so".toUTF8,name.toUTF8)]
  let test := fun (label : String) (r : Except String ByteArray) => do
    match r with
    | .error why => IO.println s!"{label} error: {why}"
    | .ok b =>
      IO.println s!"{label}: actual={b==actual}, changed={((List.range src.size).filter (fun i => src[i]! != b[i]!)).take 8}"
      IO.println s!"{label}: mapped={(MappedRequirements.checkElected (some s) b ps).isOk}, operands={(NeededReplacement.retainForeignOperands src b).isOk}"
  let stored := NeededReplacement.foreignStored src ps
  let fit := replaceSlot src name.toUTF8 false 4096 (some "libchoice.so".toUTF8)
  test "stored" stored
  test "fit" fit
  for (label,r) in [("stored",stored),("fit",fit)] do
    if let .ok b := r then test ("repair "++label) (MappedRequirements.repair src b s ps)
  let ws ← IO.ofExcept (NeededReplacement.occurrencePlan src ps s)
  test "planned occurrences" (.ok (emit src ws))
  match NeededReplacement.spellingMaterials src "libchoice.so".toUTF8 name.toUTF8 s with
  | .ok (xs,_) => IO.println s!"fallback spelling words {xs.length}"
  | .error why => IO.println why
