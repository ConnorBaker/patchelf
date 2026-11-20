import EagerRunpath
open ElfDenotation Growth LocalRoles RoleCore TypedRelocations
instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names
private def name : Name → Nat × List Nat
  | .noName => (0,[])
  | .named t => (1,t.val.map UInt8.toNat)
private def refs (rs : List (Nat × Text)) := rs.map (fun (t,s) => (t,s.val.map UInt8.toNat))
private def info (r : Row .rela) := (r.site.toNat,r.rawSymbol.toNat,r.typeCode.toNat,r.addend.toInt)
private def printValues [Repr α] (r : Except String α) : IO Unit := do
  match r with
  | .error s => IO.println ("ERROR " ++ s)
  | .ok v => IO.println ((repr v).pretty 2000000)
def main (args : List String) : IO Unit := do
  for file in args do
    let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
    printValues <| (SymbolRunpathChoice.observe src).map fun ((p,r),n) => (refs p,refs r,n.map name)
    printValues <| (RelocationNames.roleRows src).map fun (m,p) => (m.map info,p.map info)
    let pairs := fun (rows : List (Nat × Name)) => rows.map (fun (i,n) => (i,name n))
    printValues <| (RelocationNames.observe src).map fun (m,p) => (pairs m,pairs p)
    match EagerVersym.observe src with
    | .error e => IO.println ("ERROR " ++ e)
    | .ok none => IO.println "ABSENT"
    | .ok (some rows) => IO.println ((repr rows).pretty 2000000)
