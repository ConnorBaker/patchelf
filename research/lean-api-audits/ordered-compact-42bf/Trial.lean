import Patchelf.CLI.Flags
def main (xs : List String) : IO UInt32 := Patchelf.CLI.runFlags xs
