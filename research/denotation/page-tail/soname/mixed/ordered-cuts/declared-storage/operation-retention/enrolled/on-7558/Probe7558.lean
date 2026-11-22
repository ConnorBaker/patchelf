import Law
open Patchelf Elf ClassView CLI InitialLoadTail PublicAdd
def main (args' : List String) : IO Unit := do
  let src :: rest := args' | throw (IO.userError "expected original and candidates")
  let orig ← IO.FS.readBinFile src
  let roles ← IO.ofExcept (pathNameSource orig)
  let ds ← IO.ofExcept (demands orig)
  IO.println s!"roles={roles.isSome} world-span-counts={repr (ds.map (·.2.length))}"
  let a := args "$ORIGIN/../lib/long-directory-name".toUTF8 "result" #[src]
  for path in rest do
    let b ← IO.FS.readBinFile path
    match flagBytes a {} orig b with
    | .error e => IO.println s!"{path} refused={e}"
    | .ok final =>
      let obs := do retain ds (← view final) final
      IO.println s!"{path} same={final==b} retained={obs.isOk} validated={(validateBytes final).isOk} bytes={final.size}"
