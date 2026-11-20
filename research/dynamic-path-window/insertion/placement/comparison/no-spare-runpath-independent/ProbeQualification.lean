import RehomeChoice
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let value :: files := args | throw (IO.userError "TEXT FILE ...")
  let data := value.toUTF8.data.toList
  if h : ∀ b ∈ data, b ≠ 0 then
    let t : Text := ⟨data,h⟩
    for path in files do
      let src := Buffer.ofByteArray (← IO.FS.readBinFile path)
      let q := match RehomeChoice.qualify src t with
        | .ok v => s!"ok watch={v.watch.address}/{v.watch.size}"
        | .error e => "error " ++ e
      let bypass := match RehomeChoice.setWith src t (fun _ => .error "unavailable by construction") with
        | .ok _ => "preferred policy succeeded"
        | .error e => e
      IO.println s!"{path}\t{q}\t{bypass}"
  else throw (IO.userError "embedded NUL")
