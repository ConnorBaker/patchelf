import Patchelf.CLI.Flags
open Patchelf.CLI

/-- Text operands for the validator and the normal flag entry exercised here. -/
def main (args : List String) : IO UInt32 := do
  if args.head? == some "validate" then return ← cmdRoot.validate args
  runFlags args false
