import ElfTheory.FirstPath

open Editor Editor.Header ElfTheory

/-- Offer the official symbol-map width to the existing dependency and first-RUNPATH
    constructors. The dummy path asks for the same allocation, not a symbol rename. -/
def main (args : List String) : IO Unit := do
  let [file, requested] := args | throw (IO.userError "expected ELF file and target pool width")
  let some width := requested.toNat? | throw (IO.userError "bad width")
  let src ← IO.FS.readBinFile file
  let some layout := VersionOwners.Runtime.route src | throw (IO.userError "no runtime table")
  for moved in [false, true] do
    IO.println s!"TableExtent moved={moved} offered={(TableExtent.acquire? src layout width moved).isSome}"
  unless width > layout.pool.len + 1 do throw (IO.userError "expected growth")
  let name := ByteArray.mk (Array.replicate (width - layout.pool.len - 1) 120)
  let some (o, pool) := FirstPath.original? src name | throw (IO.userError "no original")
  IO.println s!"original table {pool.file.pos}/{pool.file.len}"
  for resident in [false, true] do
    for i in [:o.root.programs.size] do
      let some pos := FirstPath.position? o pool width i [] resident | continue
      let some loc := ExtendedLoad.offer? src o.root.programs i pos (pool.file.len + name.size + 1)
        | continue
      let plan := FirstPath.bind? src name o pool loc []
      IO.println s!"resident={resident} LOAD={i} at={pos} va={loc.va} plan={plan.isSome}"
      if let some p := plan then
        IO.println s!"libraryPages={p.libraryPages} bounds={p.held.all (·.stop ≤ src.size)} preserves={preserves src p.held p.writes}"
        IO.println s!"permitted={p.permitted} candidate={(FirstPath.candidate? o pool name [] i resident).isSome}"
