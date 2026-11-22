import ObjectAcquisition
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI
private def one (src : ByteArray) (s : PathNameSource) (ws : Words) (label : String) : IO Unit := do
  let qual := NonemptyObjects.fromOriginal src ws s
  let resource := match qual with | .ok _ => "licensed" | .error e => e
  let out := emit src ws
  let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "missing fresh roles")
  let old ← IO.ofExcept (initialObjectsAt src s)
  let obj ← IO.ofExcept (initialObjectsAt out t)
  let changed := (List.range src.size).filter (fun i => src[i]? != out[i]?)
  let mismatches := (old.2.zip obj.2).flatMap (fun (l,r) => (l.2.zip r.2).map (fun (a,b) => a.2 != b.2))
  IO.println s!"{label} words={ws.length} changed={changed} source={resource} retainedObjects={old==obj} declaredFile={old.1==obj.1} changedRuntimeRoles={mismatches.count true}"
private def objectContractCase (f : String) : IO Unit := do
  let src ← IO.FS.readBinFile f
  let e ← IO.ofExcept ((parse src).mapError reprStr)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source roles")
  let (ws,_,_) ← IO.ofExcept (originalStoredRows src "sampled".toUTF8 e.elf s)
  let os ← IO.ofExcept (pathObjects src s)
  for o in os do IO.println s!"declared table={o.table} ordinal={o.symbol} file={reprStr o.file} VA={o.memory.pos} bytes={o.memory.len}"
  for (p,rs) in s.worlds do
    for r in rs do
      let xs ← IO.ofExcept (runtimeObjects src s r)
      for o in xs do IO.println s!"kernel-page={p} runtime ordinal={o.symbol} VA={o.memory.pos} bytes={o.memory.len} physical={reprStr ((VersionSupport.pieces r.layers o.memory).filterMap (VersionSupport.cell src.size r.layers))}"
  one src s ws "actual indexed words"
  -- 'sampled' fits the secondary, but substituting its source byte from 8 to
  -- 30 also changes the same registered object interval.
  one src s [(⟨560,1⟩,⟨#[30]⟩)] "secondary-value mutation"
  one src s [(⟨623,1⟩,⟨#[src[623]! ^^^ 1]⟩)] "last object byte"
  one src s [(⟨624,1⟩,⟨#[src[624]! ^^^ 1]⟩)] "first byte beyond object"
  one src s ((⟨2048,1⟩,⟨#[74]⟩)::ws) "mapped file tail of second runtime symbol"
  one src s [(⟨264,1⟩,⟨#[8]⟩)] "declared st_name changes but object payload survives"
#eval show IO Unit from do
  let some p ← IO.getEnv "PATCHELF_OBJECT_SOURCE" | throw (IO.userError "missing source")
  objectContractCase p
