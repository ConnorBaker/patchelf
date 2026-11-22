import Law
open Patchelf Elf CLI ClassView MappedPathSet OrdinaryAdd

def showRequests (s : PathNameSource) (arg : ByteArray) :=
  let append := fun refs => appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg
  (goals (meaning s append)).toList.map String.fromUTF8!

def main (args : List String) : IO Unit := do
  let [path, out] := args | throw <| IO.userError "expected original and output"
  let src ← IO.FS.readBinFile path
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "missing source roles"
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let arg := "x".toUTF8
  let config := fun raw => ({values := [("--add-rpath",.inr raw)], files := #[path]} : FlagArgs)
  let named := appendPathComponent ((← IO.ofExcept (Run.dynStrings e .runpath)).getLast?.getD {}) arg
  let run := fun tag role component => do
    let old := storedRoleAppend (config component) {} src e role component named
    let new := Candidate.storedRoleAppend (config component) {} src e role component named
    match old,new with
    | .ok x,.ok y =>
      unless x == y do throw <| IO.userError "different output"
      IO.println s!"{tag}: ok {y.size}"
      if tag == "original" then IO.FS.writeBinFile out y
    | .error x,.error y =>
      unless x == y do throw <| IO.userError "different refusal"
      IO.println s!"{tag}: {x}"
    | _,_ => throw <| IO.userError "different admission"
  IO.println s!"goals={repr (showRequests s arg)}"
  run "original" s arg
  if path.endsWith "aligned" then
    let role := fun rows => {s with linked := s.linked.map (fun r => {r with strings := rows})}
    run "empty-operand" s {}
    run "missing-path" (role #[(1,some "dep".toUTF8)]) arg
    run "unreadable-path" (role #[(15,none)]) arg
    let two := role #[(29,some "run".toUTF8),(15,some "later".toUTF8)]
    IO.println s!"ordered-goals={repr (showRequests two arg)}"
    run "multiple-paths" two arg
