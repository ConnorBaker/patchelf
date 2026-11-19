import TypedGapInsertion
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [input,output,action,value] := args
    | throw (IO.userError "INPUT OUTPUT rpath|runpath|remove|roundtrip TEXT")
  let bytes := value.toUTF8.data.toList
  if noNul : ∀ b ∈ bytes, b ≠ 0 then
    let path : Text := ⟨bytes,noNul⟩
    let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
    let result : Except String Buffer := match action with
      | "roundtrip" => (TypedGapInsertion.roundTrip src .runpath path).map Subtype.val
      | "remove" => (TypedGapInsertion.realize src none).map Subtype.val
      | "rpath" => (TypedGapInsertion.realize src (some (.rpath,path))).map Subtype.val
      | "runpath" => (TypedGapInsertion.realize src (some (.runpath,path))).map Subtype.val
      | _ => .error "unknown action"
    match result with
    | .ok dst => IO.FS.writeBinFile output dst.toByteArray
    | .error e => throw (IO.userError e)
  else throw (IO.userError "path contains NUL")
