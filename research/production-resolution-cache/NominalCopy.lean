import OccurrenceErase

open Editor.ResolutionNote OccurrenceErase

def main (args : List String) : IO Unit := do
  let [original,file,erased,kind] := args | throw (IO.userError "expected three ELFs and copy kind")
  let src ← IO.FS.readBinFile original
  let copy ← IO.FS.readBinFile file
  let after ← IO.FS.readBinFile erased
  let same := kind == "nominal"
  let some roles := interpret copy | throw (IO.userError "could not interpret the new file offset")
  let some originalRoles := interpret src | throw (IO.userError "could not interpret original")
  unless (state src == state copy) == same && (roles == originalRoles) == same &&
      (residual roles == residual originalRoles) == same && residual roles == state after do
    throw (IO.userError "declared file and mapped records need independent elections")
  IO.println s!"copied {kind}: original and copy have equal roles = {same}; computed residual equals emitted file"
