import PublishedSet
open Editor Header Dynamic
open private Image Image.strtab from Editor.Dynamic

def verifyArea (dir : String) (width : Nat) : IO Unit := do
  let src ← IO.FS.readBinFile (dir ++ "/original-" ++ toString width ++ ".so")
  let out ← IO.FS.readBinFile (dir ++ "/published-" ++ toString width ++ ".so")
  let text := "a_very_big_rpath_that_is_larger_than_original"
  let some p := PublishedSet.fromSource src text | throw (IO.userError "SET failed to qualify")
  let a ← IO.ofExcept (nameAssignment src (setSearchPath false text.toUTF8) false)
  let [(i,_)] := a.clean | throw (IO.userError "expected a single retired spelling")
  let window : Area := ⟨(Image.strtab a.v).file.pos+i,width⟩
  unless p.areas.contains window && window.stop ≤ src.size && preserves src [window] p.firstWrites do
    throw (IO.userError "original subscriber did not meet the retention theorem's premises")
  unless window.bytes out == window.bytes src do throw (IO.userError "published subscriber changed")
  let mid := emit src p.firstWrites
  let diff := (List.range (min mid.size out.size)).countP (fun n => mid[n]! != out[n]!)
  unless diff == (if width == 4 then 9 else 0) do throw (IO.userError "unexpected detached extent")
  IO.println s!"source [{window.pos},{window.stop}), {diff} differences between first file and publication"

#eval show IO Unit from do
  let some dir ← IO.getEnv "SET_AREA_CASES" | throw (IO.userError "set SET_AREA_CASES")
  [4,14].forM (verifyArea dir)
