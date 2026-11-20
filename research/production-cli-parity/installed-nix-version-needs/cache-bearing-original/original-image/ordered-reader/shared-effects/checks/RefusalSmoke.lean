import SharedEffects
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for p in args do
    match SourcePlanImage.effects (← IO.FS.readBinFile p) ByteArray.empty "out" with
    | .error msg => IO.println msg
    | .ok _ => throw (IO.userError "expected refusal")
