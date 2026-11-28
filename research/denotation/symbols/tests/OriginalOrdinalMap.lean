import ElfTheory.RenamePlacement

open ElfTheory.RenamePlacement
/-- The certificate inspects only the original file and the map. -/
def original (src : ByteArray) (m : NameMap) : Option
    {matched : Bool // publication? src m = some (src,matched)} := do
  let ⟨r,elected⟩ ← (observe src).attach
  if h : r.names.all (fun n => m.getD n n == n) then
    return ⟨r.names.any m.contains,unchanged_names elected fun n hn =>
      eq_of_beq (Array.all_eq_true_iff_forall_mem.mp h n hn)⟩
  else none

def main (args : List String) : IO Unit := do
  let [file,a,b] := args | throw (IO.userError "expected original file, source and target name")
  let bytes ← IO.FS.readBinFile file
  let result := original bytes ((∅ : NameMap).insert a.toUTF8 b.toUTF8)
  IO.println (repr (result.map Subtype.val))
