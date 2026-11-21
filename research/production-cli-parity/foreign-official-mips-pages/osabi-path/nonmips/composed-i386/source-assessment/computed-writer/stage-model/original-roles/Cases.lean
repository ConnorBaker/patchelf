import OriginalRoles
import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded CLI PoolAppend I386Image I386Process

private def run (src raw : ByteArray) (code : UInt8) (force : Bool) :
    Except String (Bool × Bool × Bool × Nat) := do
  let v ← view src
  let staged ← setClassOsAbi v src code
  let o ← original staged raw
  let tag := if force then 15 else 29
  let q ← o.prepare tag 4096
  let s ← q.observe o
  let p := q.stage.model o
  let ⟨linked,runtime,_⟩ ← q.finishedNames o s
  let chosen := q.publicRolesFromNames src v o s linked runtime
  let old ← v.stringRoles src
  let rs ← (← view p.out).stringRoles p.out
  let fresh ← setClassPath staged raw force none 4096 false
  let publicRel := retainRuntimeRelocations src p.out
  let publicPath := checkPathRoleRequest old rs (some (tag,raw)) []
  match chosen with
  | .ok cert =>
    unless cert.before==old && cert.after==rs && cert.after.length==3 do throw "stale public roles"
  | .error e =>
    unless e=="OS ABI changes relocation sample" do throw e
  unless p.out==fresh do throw "actual setter differs from computed output"
  return (chosen.isOk,publicRel.isOk,publicPath.isOk,p.out.size)

def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args.head!
  let v ← IO.ofExcept (view src)
  let ds ← IO.ofExcept (v.section src ".dynamic")
  let rows ← IO.ofExcept (v.format.rows src ds.file)
  let i ← IO.ofExcept (uniqueIndex rows (·.1==17) "REL")
  for (label,b,expect) in [("ordinary",src,true),
      ("headers7",← IO.ofExcept (v.format.put src v.format.dynamic (ds.file.pos+i*v.format.dynamic.size) .value 0x8048004),false),
      ("neighbor8",← IO.ofExcept (v.format.put src v.format.dynamic (ds.file.pos+i*v.format.dynamic.size) .value 0x8048008),true)] do
    for code in [0,3] do
      for force in [false,true] do
        for raw in ["$ORIGIN/libs".toUTF8,"$ORIGIN/libs".toUTF8.push 0 ++ "X".toUTF8] do
          let (permit,rel,path,n) ← IO.ofExcept (run b raw code force)
          unless permit==(expect || code==0) && rel==permit && path do throw (IO.userError label)
          IO.println s!"{label} code={code} force={force} size={raw.size} qualify={permit} rel={rel} paths={path} bytes={n}"
