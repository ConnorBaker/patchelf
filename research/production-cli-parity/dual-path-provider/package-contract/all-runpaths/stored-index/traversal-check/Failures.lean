import RowEdit
open Patchelf.Elf ClassView PackageRpath.Stored

def pool : ByteArray := ⟨#[65,0,66,0]⟩
example {p : ByteArray} (seen : (StringTable.mk p).lookup 0 = some "A".toUTF8) :
    Lifts p (fun _ => 0) (fun _ => "A".toUTF8) := fun _ _ _ => seen

local instance [BEq e] [BEq a] : BEq (Except e a) where
  beq
    | .ok x,.ok y => x==y
    | .error x,.error y => x==y
    | _,_ => false

def main : IO Unit := do
  unless (StringTable.mk pool).lookup 0 == some "A".toUTF8 do throw (IO.userError "invalid fixture")
  let edit := fun xs => refStrings pool (editRows (fun _ => 0) xs).1.toArray
  let invalid := Except.error "invalid dynamic string"
  let bad := [(29,99)]
  unless refStrings pool bad.toArray == invalid &&
      edit bad == .ok #[(15,"A".toUTF8)] do throw (IO.userError "missing path should become readable")
  unless edit [(1,99),(29,99)] == invalid &&
      edit [(15,99),(29,2)] == invalid do throw (IO.userError "earlier invalid read should remain an error")
  unless edit [(15,2),(20,99),(1,2),(29,2)] ==
      .ok #[(15,"B".toUTF8),(1,"B".toUTF8),(15,"A".toUTF8)] do throw (IO.userError "filter/order mismatch")
  IO.println "missing final path repaired; earlier missing NEEDED/path still fails; filtered row and last occurrence read back"
