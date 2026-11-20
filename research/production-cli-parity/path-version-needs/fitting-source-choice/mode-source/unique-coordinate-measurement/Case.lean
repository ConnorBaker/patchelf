import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
def main : IO Unit := do
  for (rs,tag,role,missing) in [
    (#[],5,"pool","missing"),
    (#[(4,11),(7,1)],5,"number","absent"),
    (#[(6,0)],6,"one","double"),
    (#[(5,77),(6,3),(7,9)],6,"slot","missing"),
    (#[(5,42),(5,42)],5,"duplicate","unused"),
    (#[(5,41),(7,3),(5,42)],5,"different",""),
    (#[(0,0),(0,7)],0,"","sentinel")] do
    IO.println (repr (dynamicValue rs tag role missing))
