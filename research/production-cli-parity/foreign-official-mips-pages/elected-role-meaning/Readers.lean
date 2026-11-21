import Comparison
open Patchelf Patchelf.Elf ClassView MappedRequirements RoleComparison

def runCheck (src dst : ByteArray) (old : Bool) : Except String Unit := do
  let ok ← if old then do
    let a ← oldVersions src
    pure (a == (← oldVersions dst))
  else do
    let a ← mipsPathVersions src
    pure (a == (← mipsPathVersions dst))
  need ok "MIPS version or symbol meaning changed"

def main (args : List String) : IO UInt32 := do
  let [mode,source,target,request] := args | return 2
  let src ← IO.FS.readBinFile source
  if mode == "i386" then
    let .ok (some a) := elect src | throw (IO.userError "no i386 roles")
    let actual := a.meaning []
    let old := oldMeaning a []
    let changed := a.meaning [("libchoice.so".toUTF8,"libother.so".toUTF8)]
    IO.println s!"roles={a.roles.length} equal={old == actual} renamed={changed != actual} originalCheck={reprStr (checkElected (some a) src [])}"
    return 0
  let out ← if mode == "compare" then IO.FS.readBinFile target else do
    let result := setClassPath src request.toUTF8 (mode == "force") none 4096 false
    match result with
    | .error e => IO.println s!"writer refused {e}"; pure src
    | .ok out => IO.FS.writeBinFile target out; pure out
  let a := runCheck src out true
  let b := runCheck src out false
  IO.println s!"old={reprStr a} new={reprStr b}"
  return if (reprStr a) == (reprStr b) then 0 else 1
