import Ranked
open Patchelf.Elf Patchelf.Elf.ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile "/bin/true"
  let .ok e := parseImage src | throw (IO.userError "base parser failed")
  let some row := e.sections[0]? | throw (IO.userError "no section")
  let n := 32768
  let input : ByteArray := ⟨Array.replicate (64*n) 0⟩
  let e := { e with sections := Array.replicate n row }
  let f := if args == ["ranked"] then @rankedSectionRows Nat else @sectionRows Nat
  let begin ← IO.monoMsNow
  let .ok (seen,true) := f (fun x _ b => x + b.size) e input (n/2) 0 0
    | throw (IO.userError "unexpected row outcome")
  unless seen == 64*(n-1) do throw (IO.userError "missed a row")
  let finish ← IO.monoMsNow
  IO.println s!"{seen} summed row bytes, {finish-begin} ms"
