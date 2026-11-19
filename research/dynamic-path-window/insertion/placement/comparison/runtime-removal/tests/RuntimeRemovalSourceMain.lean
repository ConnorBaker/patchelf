import RuntimeRemovalProof
open ElfDenotation Growth RuntimeTrailingRemoval NameOnly.RuntimeCore

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let (order,h) ← IO.ofExcept (runtimeHeader source)
  let programs ← IO.ofExcept (readPrograms source order h)
  let payload ← IO.ofExcept (SharedDynamicFormat.decode owners source order programs)
  let [owner] := programs.filter (fun p => p.kind.val == 2) | throw (IO.userError "owner")
  let last::rest := payload.rows.reverse | throw (IO.userError "rows")
  let kept := rest.reverse
  let result := decide (Resources source h owner payload kept last)
  IO.println s!"sourceResources={result};liveRows={payload.rows.length};kept={kept.length}"
  unless result do throw (IO.userError "source resources reject")
