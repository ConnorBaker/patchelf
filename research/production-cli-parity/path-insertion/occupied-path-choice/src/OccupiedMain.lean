import OccupiedPath

/-- With no lane argument, only the ordered strings and relocations are elected. -/
def main (args : List String) : IO Unit := do
  let (file,request,dest,lane) ← match args with
    | [file,request,dest] => pure (file,request,dest,none)
    | [file,request,dest,watch] => do
      let some n := watch.toNat? | throw (IO.userError "invalid PHT byte")
      if h : n < 8 then pure (file,request,dest,some (⟨n,h⟩ : Fin 8))
      else throw (IO.userError "p_filesz lane must be in [0,8)")
    | _ => throw (IO.userError "usage: INPUT REQUEST-BYTES-FILE OUTPUT [P_FILESZ_LANE]")
  Patchelf.Research.OccupiedPath.writeAt file dest (← IO.FS.readBinFile request) lane
