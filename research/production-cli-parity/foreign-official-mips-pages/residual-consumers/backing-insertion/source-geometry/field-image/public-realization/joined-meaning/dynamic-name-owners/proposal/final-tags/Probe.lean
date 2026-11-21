import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def nine (b : ByteArray) := (do
  let v ← view b
  let dyn ← v.section b ".dynamic"
  let pool ← v.section b ".dynstr"
  let named ← pathRoleStrings (pool.file.bytes b) (← v.format.rows b dyn.file)
  let mapped ← v.worldValues b .both fun _ layers origins => origins.mapM fun o => do
    let (_,rs) ← v.mappedDynamic b layers o
    let (_,p) ← v.mappedPool b layers rs
    pathRoleStrings p rs
  return (named,mapped) : Except String _)
def main (args : List String) : IO Unit := do
  let [original, emitted] := args | throw (IO.userError "original output")
  let s ← IO.FS.readBinFile original
  let e ← IO.FS.readBinFile emitted
  let raw := "/nonexistent:$ORIGIN/libs".toUTF8
  let a := setPathRefs 29 (some raw)
  let v ← IO.ofExcept (view e)
  let d ← IO.ofExcept (v.section e ".dynamic")
  let rows ← IO.ofExcept (v.format.rows e d.file)
  let origV ← IO.ofExcept (view s)
  let origFour ← IO.ofExcept (origV.dynamicStrings s)
  let origDirect ← IO.ofExcept (runtimeStrings origV s)
  let mut authentic := false
  let mut extra := false
  let mut invalid := false
  for (before,after) in [(0x70000001,0x70000001),(0x70000001,0x6ffffefc),(12,0x6ffffefc)] do
    let some i := rows.findIdx? (fun r => r.1 == before) | throw (IO.userError "missing row")
    let b ← IO.ofExcept (v.format.put e v.format.dynamic (d.file.pos+i*v.format.dynamic.size) .tag after)
    let w ← IO.ofExcept (view b)
    let four := (← IO.ofExcept (w.dynamicStrings b)) == a origFour
    let direct := (← IO.ofExcept (runtimeStrings w b)) == a origDirect
    let roles := (retainMipsRoles s b (some a)).isOk
    let obj := (← IO.ofExcept (mipsPathObjects b)) == (← IO.ofExcept (mipsPathObjects s))
    let vers := (← IO.ofExcept (mipsPathVersions b)) == (← IO.ofExcept (mipsPathVersions s))
    let reloc := (retainRuntimeRelocations s b).isOk
    let all := four && direct && roles && obj && vers && reloc
    let nn := (nine b).toOption
    let eq := nn == (nine e).toOption
    IO.println (i,d.file.pos+i*v.format.dynamic.size,rows[i]!.2,all,nn.isSome,eq)
    if before==after then authentic := all && eq && nn.isSome && (← IO.ofExcept (setClassPath s raw false none 4096 false)) == e
    else if before == 12 then invalid := all && nn.isNone
    else extra := all && nn.isSome && !eq
  unless authentic && extra && invalid do throw (IO.userError "guard controls")
