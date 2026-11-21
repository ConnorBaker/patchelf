import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI

/-- Test the actual original/final nine-tag read in each elected role. -/
def reads (src : ByteArray) (tag : Nat) (expected : List (List UInt8)) : Bool := Id.run do
  let .ok view := ClassView.view src | return false
  let .ok roles := view.stringRoles src ClassView.pathStringTag | return false
  let values := roles.map fun rs => rs.toList.filterMap fun (k,q) =>
    if k == tag then some q.data.toList else none
  return values == expected.map ([·])

def main (args : List String) : IO UInt32 := do
  let [file,tag,kind] := args | return 2
  let bs ← IO.FS.readBinFile file
  let want := if kind == "changed" then [[],[3],[3]] else [[],[],[]]
  let some key := tag.toNat? | return 2
  unless reads bs key want do return 1
  return 0
