import WatchedWithdraw
open Patchelf.Research
def main (args : List String) : IO Unit := do
  let [mode,file,text,va,old,live,deleted,out] := args | throw (IO.userError "MODE FILE TEXT VA OLD-KEY LIVE-KEY EXCLUDED-BYTE OUTPUT")
  let some addr := va.toNat? | throw (IO.userError "expected a decimal application VA")
  let some byte := deleted.toNat? | throw (IO.userError "expected a decimal byte")
  unless byte < 256 do throw (IO.userError "excluded byte must be less than 256")
  WatchedPublication.publish (← IO.FS.readBinFile file) mode text ⟨addr,4⟩ ⟨old.toUTF8,live.toUTF8⟩ byte.toUInt8 out
