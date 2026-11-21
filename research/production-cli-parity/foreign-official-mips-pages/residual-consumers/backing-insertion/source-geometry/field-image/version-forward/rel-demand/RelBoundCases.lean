import PublicFile
open Patchelf Elf ClassView Fields Fields.VersionGrowth MappedVersym
def run (src : ByteArray) (hash : Nat) : Except String (List (Nat × Nat × Nat × Nat)) := do
  let v ← view src
  let xs ← phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
  let mut result := []
  for (page,pages,roots) in xs do
    for root in roots do
      let (dyn,rs) ← v.mappedDynamic src pages root
      let p ← v.mappedPool src pages rs
      let ds ← v.observeRelocationRows src (some pages) rs fun f _ t _ => demandedCount f t
      let asRead ← observeRows v src pages dyn rs p.2
      let projected := {v with sections := #[]}
      let rs' := rs.map fun (tag,x) => (tag,if tag==4 then hash else x)
      need ((← v.runtimeBytes (some pages) src hash 8).data.all (· == 0)) "expected empty supplied hash header"
      let fromRel ← observeRows projected src pages dyn rs' p.2
      result := (page,ds.foldl max 0,asRead.names.size,fromRel.names.size)::result
  return result.reverse
def main (args : List String) : IO Unit := do
  let [file,hash,ordinal] := args | throw (IO.userError "file hash-header-address ordinal")
  let expected := ordinal.toNat!
  let result ← IO.ofExcept (run (← IO.FS.readBinFile file) hash.toNat!)
  unless result.length==10 && result.all (fun (_,n,decl,low) => n==expected+1 && decl==10 && low==n) do
    throw (IO.userError (reprStr result))
  IO.println result
