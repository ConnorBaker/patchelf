import Patchelf.CLI.Flags
def main (args : List String) : IO UInt32 := Patchelf.CLI.runFlags args (process := true)
