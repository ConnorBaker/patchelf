import RetainedTextPlacement
open ElfDenotation Growth

def main (args : List String) : IO Unit := do
  let [input,output,pageText,budgetText,mode] := args
    | throw (IO.userError "expected INPUT OUTPUT PAGE BYTE_BUDGET body|headers|observed|exchange|pool|strings")
  let some page := pageText.toNat? | throw (IO.userError "invalid page")
  let some budget := budgetText.toNat? | throw (IO.userError "invalid budget")
  unless mode == "headers" || mode == "body" || mode == "observed" || mode == "exchange" || mode == "pool" || mode == "strings" do throw (IO.userError "invalid mode")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let result := if mode == "strings" then
      (RetainedTextPlacement.realize src page budget).map Subtype.val
    else if mode == "pool" then
      (StationaryPoolChoice.realize src page budget).map Subtype.val
    else if mode == "exchange" then
      (NoteSwapRemoval.realize src page budget).map Subtype.val
    else if mode == "observed" then
      (ObservedRemoval.realize src page budget).map Subtype.val
    else (ScopedBackingRemoval.realize src page budget (mode == "headers")).map Subtype.val
  match result with
  | .error e => throw (IO.userError e)
  | .ok target => IO.FS.writeBinFile output target.toByteArray
