import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def observe (src out : ByteArray) (label : String) : IO Unit := do
  let roles ← IO.ofExcept ((← IO.ofExcept (view out)).stringRoles out pathStringTag)
  IO.println (label, roles.map fun rs => rs.map fun (t,b) => (t,String.fromUTF8! b))
  let nh ← IO.ofExcept (roleNotes out)
  IO.println (label, nh.map fun (p,rs) => (p,rs.map fun (gs : RetainedNotes) => gs.map fun (rows : List NoteMeaning) => rows.map fun (x : NoteMeaning) => (x.1,String.fromUTF8! x.2.1,x.2.2.size)))
  let (ov,oa) ← IO.ofExcept (interpret src)
  let (nv,na) ← IO.ofExcept (interpret out)
  IO.println (label,"nominal versions",oa == na && ov.filter Prod.fst == nv.filter Prod.fst,
    "payloads",repr (keepDependencyPayloads src out),"mapped versions",repr (retainCacheRemovalRoles src out),
    "absent",((noRuntimeCache out.size).run out).isOk)
#eval do
  let src ← IO.FS.readBinFile "cached"
  for label in ["cached","stationary","new/readd","new/changed","new/absent","cpp/readd","cpp/changed","cpp/absent"] do
    observe src (← IO.FS.readBinFile label) label
