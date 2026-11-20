import Patchelf.CLI.Flags
def main (argv : List String) : IO UInt32 := Patchelf.CLI.runFlags argv true
