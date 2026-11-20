import FreshStored
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport
def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "original request")
  let src ← IO.FS.readBinFile file
  let text := request.toUTF8
  let (s,ws,_,codes) := (← IO.ofExcept (pickedVersion src text false)).val
  let some target ← IO.ofExcept (pathNameSource (emit src ws)) | throw (IO.userError "missing candidate role")
  let some r := s.linked[0]? | throw (IO.userError "missing linked source")
  let some u := target.linked[0]? | throw (IO.userError "missing target")
  match a : pathRoleStrings r.pool r.rows, b : pathRoleStrings u.pool u.rows with
  | .ok old,.ok new =>
    for displacement in [0,1] do
      let cell := fun i => pure (s.view.format.dynamic.locate .value (r.extent.pos+i*s.view.format.dynamic.size+displacement))
      IO.println s!"displacement={displacement} siteEvidence={(plannedRole text false codes cell r.pool u.pool r.rows u.rows old new a b).isOk}"
  | _,_ => throw (IO.userError "missing strings")
