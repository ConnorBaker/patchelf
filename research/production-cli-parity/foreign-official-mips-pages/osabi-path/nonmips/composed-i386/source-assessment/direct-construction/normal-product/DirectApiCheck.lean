module
public import Patchelf.CLI.Flags
@[expose] public section
open Patchelf Elf ClassView
#check PoolAppend.Direct.prepare
#check PoolAppend.Direct.construct
#check PoolAppend.Direct.construct_of_prepare
#check Patchelf.CLI.runFlags
#check Patchelf.CLI.classOsAbiPath
example (p : PoolAppend.Direct.Plan src text tag page)
    (h : PoolAppend.Direct.prepare src text tag page = .ok p) :
    PoolAppend.Direct.construct src text tag page = .ok ⟨p.out,p.effect⟩ :=
  PoolAppend.Direct.construct_of_prepare p h
