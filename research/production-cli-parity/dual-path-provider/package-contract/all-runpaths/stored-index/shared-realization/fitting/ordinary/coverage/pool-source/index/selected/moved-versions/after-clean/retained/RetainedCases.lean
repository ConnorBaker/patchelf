import FinalVersions74
open Patchelf Elf ClassView PathVersionNeeds
def main (args : List String) : IO Unit := do
  let [file,expected] := args | throw (IO.userError "expected source and disposition")
  let src ← IO.FS.readBinFile file
  let r ← IO.ofExcept (Moved.qualify src "$ORIGIN/../lib".toUTF8)
  let ⟨t,_⟩ ← IO.ofExcept r.reopen
  let got := FinalVersion.retained r t
  let check := PathVersionNeeds.check src r.before r.clean t
  if expected=="yes" then
    let _ ← IO.ofExcept got
    let _ ← IO.ofExcept check
    IO.println "original-derived success; independent selected check ok"
  else
    let .error msg := got | throw (IO.userError "unexpected qualification")
    let .error reason := check | throw (IO.userError "unexpected actual success")
    IO.println s!"source refusal: {msg}; actual checker: {reason}"
