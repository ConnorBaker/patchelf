import Patchelf.Main
open Patchelf Elf CLI ClassView
/-- Elect each runtime DYNAMIC again. Match each hash address to its separately named
    section and read the complete section extent through this page image. -/
def runtime (bs : ByteArray) : Except String (List (Nat × Nat × Nat × Bool × Bool × ByteArray × ByteArray)) := do
  let v ← view bs
  let some layers := v.i386Pages bs | throw "missing page interpretation"
  let roles ← v.i386ProgramRoles bs layers
  roles.mapM fun origin => do
    let (addr,rows) ← v.mappedDynamic bs layers origin
    let d ← v.section bs ".dynamic"
    let [slot] := (rows.toList.zipIdx.filter fun x => x.1.1 == 21).map Prod.snd | throw "DEBUG multiplicity"
    let va := addr+8*slot+4
    let phys ← v.runtimeOrigin (some layers) bs va 4
    let anchor := d.file.pos+8*slot+4
    let table := fun tag name => do
      let [(_,p)] := rows.toList.filter (fun r => r.1 == tag) | throw "hash multiplicity"
      let s ← v.section bs name
      if s.addr != p then throw "hash address disagreement"
      let bytes ← v.runtimeBytes (some layers) bs p s.file.len
      if bytes != s.file.bytes bs then throw "hash bytes disagreement"
      pure bytes
    return (origin,va,phys.pos,phys == ⟨anchor,4⟩,OrderedAdd.writable v bs va,← table 4 ".hash",← table 0x6ffffef5 ".gnu.hash")
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "client"
  let old ← IO.ofExcept (runtime src)
  let v ← IO.ofExcept (view src)
  let names := (← IO.ofExcept (v.stringRoles src pathStringTag)).map (addedDynamicStrings ["libfoo.so".toUTF8])
  for n in ["sparse","stable","cycle"] do
    let b ← IO.FS.readBinFile n
    let t ← IO.ofExcept (view b)
    let obs ← IO.ofExcept (runtime b)
    let hashes := fun (l : List (Nat × Nat × Nat × Bool × Bool × ByteArray × ByteArray)) => l.map fun r => (r.2.2.2.2.2.1,r.2.2.2.2.2.2)
    let same := hashes old == hashes obs
    let imports := (← IO.ofExcept (i386Imports src)) == (← IO.ofExcept (i386Imports b))
    let objects := (← IO.ofExcept (i386PathObjects src)) == (← IO.ofExcept (i386PathObjects b))
    let path := (← IO.ofExcept (t.stringRoles b pathStringTag)) == names
    let rows ← IO.ofExcept (retainRuntimeRelocations src b)
    unless same && imports && objects && path && obs.length == 2 && obs.all (fun r => r.2.2.2.1 && r.2.2.2.2.1) do
      throw (IO.userError "observer mismatch")
    IO.println s!"{n} names/imports/objects/relocs/both-hash-payloads=true {repr (obs.map fun r => (r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1.size,r.2.2.2.2.2.2.size))} {repr rows}"
