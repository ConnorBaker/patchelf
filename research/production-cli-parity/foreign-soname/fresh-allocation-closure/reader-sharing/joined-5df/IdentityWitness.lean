import StoredSonameIdentity

open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.StoredSoname

/-- Materialize the original-source premises of identity without executing the setter. -/
def identityWitness (src text : ByteArray) :
    Except String (PLift (setClassSoname src text 4096 false = .ok src)) := do
  let ⟨v,decoded⟩ ← marked (view src)
  if dso : v.objType = 3 then
    if visible : (StringTable.mk (text.push 0)).lookup 0 = some text then
      let ⟨refs,read⟩ ← marked (v.stringRoles src)
      if same : refs.all (fun row => sonameMeaning row == some text) = true then
        return ⟨identity 4096 false decoded dso visible read same⟩
  throw "roles do not already select the requested present SONAME"

def main (args : List String) : IO Unit := do
  let [input,text] := args | throw (IO.userError "expected input and requested SONAME")
  let src ← IO.FS.readBinFile input
  match identityWitness src text.toUTF8 with
  | .ok _ => IO.println "source proves identical output"
  | .error e => throw (IO.userError e)
