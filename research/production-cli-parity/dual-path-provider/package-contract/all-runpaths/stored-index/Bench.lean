import Stored
open PackageRpath.Stored PackageRpath.Action
def main (args : List String) : IO Unit := do
  let [file,req] := args | throw (IO.userError "file, spelling")
  let b ← IO.FS.readBinFile file
  let ⟨(),_,_,r⟩ ← IO.ofExcept (original b)
  let some cur := PackageRpath.finalText r.rows | throw (IO.userError "no path")
  let s := site r
  let w := req.toUTF8
  let ref ← IO.mkRef (none : Option Nat)
  let a ← IO.monoNanosNow
  ref.set (pick s w cur (fun _ => true))
  let dt := (← IO.monoNanosNow)-a
  let k ← ref.get
  IO.println s!"lookup {repr k} pool {s.runtime.bytes.size} ns {dt}"
  let t ← IO.monoNanosNow
  match construct b w with
  | .ok result => IO.println s!"published size {result.val.size} ns {(← IO.monoNanosNow)-t}"
  | .error msg => IO.println s!"refused {msg} ns {(← IO.monoNanosNow)-t}"
