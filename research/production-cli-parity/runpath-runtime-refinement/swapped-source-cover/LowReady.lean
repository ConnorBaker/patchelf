import PlacedPoolChoice
open ElfDenotation Growth LocalRoles RoleCore
def main (args : List String) : IO Unit := do
  for path in args do
    let file := Buffer.ofByteArray (← IO.FS.readBinFile path)
    let raw := "$ORIGIN/lib".toUTF8.data.toList
    if clean : ∀ b ∈ raw, b ≠ 0 then
      match PlacedPoolChoice.choose file ⟨raw,clean⟩ (fun _ => true) with
      | .ok p => IO.println s!"accepted {p.idx}"
      | .error e => IO.println s!"refused {e}"
