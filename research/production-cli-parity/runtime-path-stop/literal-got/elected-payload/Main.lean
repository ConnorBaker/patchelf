import OpaqueElection
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw <| IO.userError "INPUT OUTPUT"
  let src ← IO.FS.readBinFile input
  let plan ← IO.ofExcept <| OpaqueElection.propose src
  let ws := plan.words
  let out ← IO.ofExcept <| OpaqueElection.realize src
  IO.FS.writeBinFile output out.val
  IO.println s!"words={ws.length} widths={ws.map (·.1.len)}"
  IO.println s!"sameSize={out.val.size == src.size} osPayloadsSame={(← IO.ofExcept <| osPathPayloads src) == (← IO.ofExcept <| osPathPayloads out.val)}"
