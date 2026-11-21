import Patchelf.CLI.Flags
def main (args : List String) := Patchelf.CLI.runFlags args (process := false)
