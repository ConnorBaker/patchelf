import PureMode
import ModePublishedRoles
open Patchelf Elf ClassView StoredNeeded

private def observe (b : ByteArray) (force : Bool) := (do
  let text := "/nonexistent".toUTF8
  let r ← ModeCommand.pureSource b text force
  let out := emit b r.source.ws
  let tag := if force then 15 else 29
  have mode : tag=15 ∨ tag=29 := by cases force <;> simp [tag]
  let _ ← ModeCommand.publishedRoles r.source r.capture mode
  let _ ← CLI.mipsModePublication b out text tag
  let v := r.source.v
  let worlds ← phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both
  let old ← v.mipsRoles b false
  let mut words := #[]
  for (page,layers,_) in worlds do
    let some roles := old.lookup page | throw "missing original debugger role"
    let sites ← roles.mapM fun (debug,_) => do
      let some (_,addr) := debug | throw "missing debugger word"
      let before ← v.runtimeBytes (some layers) b addr 4
      let after ← v.runtimeBytes (some layers) out addr 4
      return (addr,v.format.read before 0 4,v.format.read after 0 4)
    words := words.push (page,sites)
  return (r.source.ws.length,words) : Except String _)

#eval show IO Unit from do
  let some path ← IO.getEnv "PATCHELF_REVIEW_ORIGINAL" | throw (IO.userError "set PATCHELF_REVIEW_ORIGINAL")
  let original ← IO.FS.readBinFile path
  let write := fun (b : ByteArray) (off value : Nat) =>
    (List.range 4).foldl (fun y i => y.set! (off+i) ((value >>> (8*i)).toUInt8)) b
  let writable := write original (52+4*32+24) 7
  let alias_ := write writable 664 (2^32+556-660)
  for (label,b) in [("original",original),("writable",writable),("mapped-word",alias_)] do
    for force in [true,false] do IO.println s!"{label} {force} {repr (observe b force)}"
