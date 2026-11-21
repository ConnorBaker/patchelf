import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def refs (src : ByteArray) : Except String (List (Nat × List PathStrings)) := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let linked ← pathRoleStrings (pool.file.bytes src) (← v.format.rows src dyn.file)
  let roles ← v.worldValues src .both fun _ layers origins => origins.mapM fun origin => do
    let (_,rows) ← v.mappedDynamic src layers origin
    let (_,bs) ← v.mappedPool src layers rows
    pathRoleStrings bs rows
  return (0,[linked])::roles

def main (args : List String) : IO Unit := do
  let [file,request,mode,dest] := args | throw (IO.userError "input request force|default output")
  let src ← IO.FS.readBinFile file
  let force := mode=="force"
  let tag := if force then 15 else 29
  let raw := request.toUTF8
  let clean ← IO.ofExcept (mipsPathSource (← IO.ofExcept (view src)) src false)
  let out ← IO.ofExcept (setClassPath src raw force none 4096 false)
  let old ← IO.ofExcept (refs src)
  let expected := old.map fun (pg,rs) => (pg,rs.map fun r => r.map fun (k,b) => if pathTag k then (tag,some raw) else (k,b))
  unless (← IO.ofExcept (refs out))==expected && (← IO.ofExcept (mipsPathVersions src))==(← IO.ofExcept (mipsPathVersions out)) do
    throw (IO.userError "reopened observations disagree")
  IO.FS.writeBinFile dest out
  IO.println (src.size,out.size,src != clean,old.map (fun x => x.2.length))
