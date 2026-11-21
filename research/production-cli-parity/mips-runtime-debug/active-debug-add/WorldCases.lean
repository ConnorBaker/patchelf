import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def activeViews (src : ByteArray) := (do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let named ← v.format.rows src dyn.file
  let worlds ← v.worldValues src .both fun _ layers origins => origins.mapM fun origin => do
    let (addr,rows) ← v.mappedDynamic src layers origin
    return (addr,rows)
  return (dyn.addr,named,worlds) : Except String _)

def requested (s : Nat × Array (Nat × Nat)) :=
  if activeDebug s.2 then s else (s.1,#[(21,0)] ++ s.2.map fun (k,v) =>
    (k,if k==0x70000035 then (v+2^32-8)%2^32 else v))

def check (src out : ByteArray) := (do
  let (a,r,w) ← activeViews src
  let (b,t,z) ← activeViews out
  need (requested (a,r) == (b,t) && w.map (fun (p,rs) => (p,rs.map requested)) == z)
    "changed ordered rows or missing DEBUG"
  retainMipsRoles src out (some id)
  let (l,x,_) ← mipsPathVersions src
  let (m,y,_) ← mipsPathVersions out
  need (l==m && x==y) "changed linked or mapped versions"
  need ((← mipsPathObjects src) == (← mipsPathObjects out)) "changed object bytes"
  return w.map fun (p,rs) => (p,rs.length) : Except String _)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected case directory")
  for (old,new) in [("source","lean-source"),("libfoo","lean-libfoo"),("libbar","lean-libbar"),
    ("relative","lean-relative"),("dormant","lean-dormant"),("lean-relative-path","lean-relative-fd"),
    ("lean-source-path","lean-source-fd")] do
    let roles ← IO.ofExcept <| check (← IO.FS.readBinFile (root++"/"++old)) (← IO.FS.readBinFile (root++"/"++new))
    IO.println s!"{old} -> {new}: {roles}"
