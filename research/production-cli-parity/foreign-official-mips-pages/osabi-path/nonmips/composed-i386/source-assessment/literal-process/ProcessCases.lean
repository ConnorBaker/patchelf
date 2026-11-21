import I386Process
open Patchelf Elf ClassView CLI GroupDispatch I386Process
private def exercise : IO Unit := do
  let some dir ← IO.getEnv "I386_CASES" | throw (IO.userError "I386_CASES")
  let input := dir++"/input.elf"
  let src ← IO.FS.readBinFile input
  let initial ← IO.ofExcept (view src)
  let before ← IO.ofExcept (initial.stringRoles src)
  for raw in ["$ORIGIN/libs",""] do
    for force in [false,true] do
      for named in ["SYSV","Linux"] do
        let mut prev : Option ByteArray := none
        for order in [false,true] do
          let dest := dir++"/out"
          let rc ← _root_.main (command order raw named dest input force)
          unless rc == 0 do throw (IO.userError s!"grouped rc {rc}: {raw}/{named}")
          let out ← IO.FS.readBinFile dest
          if let some last := prev then unless out == last do throw (IO.userError "different output by argv order")
          prev := some out
          let v ← IO.ofExcept (view out)
          let after ← IO.ofExcept (v.stringRoles out)
          let code : UInt8 := if named == "Linux" then 3 else 0
          unless out[7]? == some code && before.length == after.length &&
              (before.zip after).all (fun (a,b) => retained b == retained a &&
                paths b == wanted a (if force then 15 else 29) raw.toUTF8) do
            throw (IO.userError "different independently elected path/ABI")
        IO.println s!"{repr raw}/{force}/{named}: both argv orders agree; {before.length} roles"
  let raw := ByteArray.mk #[0,65]
  let e := ByteArray.empty
  let q := fun (s t : Refs) (raw : ByteArray) => (checkPathRoleRequest [s] [t] (some (29,raw)) []).isOk
  let proofs := [q #[] #[] e, q #[] #[(29,e)] e, q #[] #[(29,e)] raw,
    q #[] #[] raw, q #[(15,"old".toUTF8)] #[(29,e)] e, q #[(15,"old".toUTF8)] #[] e]
  unless proofs == [true,false,true,false,true,false] do throw (IO.userError s!"empty controls {repr proofs}")
  IO.println s!"absent, leading NUL and existing path controls: {repr proofs}"
#eval exercise
