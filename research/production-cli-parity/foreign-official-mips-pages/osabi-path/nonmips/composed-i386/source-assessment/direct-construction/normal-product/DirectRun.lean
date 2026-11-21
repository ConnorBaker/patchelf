module
public import Patchelf.CLI.Flags
import all Patchelf.CLI.Flags
meta import Patchelf.CLI.Flags
open Patchelf.CLI
@[expose] public unsafe def main (args : List String) : IO UInt32 := runFlags args true
