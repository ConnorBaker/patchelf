import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO UInt32 :=
  runFlags args false (fun _ => [FileConsumer.retain "file bytes" (fun b => Except.ok b)])
