import Patchelf.Main
import FactorAction
open Patchelf Elf CLI ClassView StoredNeeded

/-- Substitution changes the provider of a selected version. All other acquired fields stay in the packet. -/
def requestedImports (pairs : List Names) (old : List (I386Startup × I386Uses)) :
    List (I386Startup × I386Uses) :=
  old.map fun (x : I386Startup × I386Uses) =>
    (x.1.map (fun d => (rename pairs d.1,d.2)),
     match x.2 with
     | .inl unversioned => .inl unversioned
     | .inr versioned => .inr (versioned.map fun (r,k,o,i) =>
        (r,k,o,{i with binding := VersionReference.mapBinding (rename pairs) i.binding})))

private def text (b : ByteArray) := (String.fromUTF8? b).getD "<non-UTF8>"
def report (src out : ByteArray) (force : Bool) : Except String String := do
  let pairs := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
  let tag := if force then 15 else 29
  let rows := fun b => do (← view b).stringRoles b pathStringTag
  let old ← rows src
  let fresh ← rows out
  let request := some (tag,"$ORIGIN/a".toUTF8)
  checkPathRoleRequest old fresh request pairs
  let a ← i386Imports src
  let b ← i386Imports out
  need (a != b && requestedImports pairs a == b) "literal equality and substitution did not separate"
  let render := fun (vals : List (I386Startup × I386Uses)) =>
    vals.map fun (packet : I386Startup × I386Uses) => ((packet.1.map fun d => (text d.1,d.2.1,d.2.2.map fun (h,f,x,n) => (h,f,x,text n))),
      match packet.2 with
      | .inl _ => []
      | .inr paths => paths.toList.map fun (row : Nat × Nat × Nat × PathVersionNeeds.Import) => (row.1,row.2.1,row.2.2.1,text row.2.2.2.name,
        match row.2.2.2.binding with
        | .imported req => some (text req.provider,text req.names.1,req.hash,req.hidden)
        | .exact _ req => req.map fun (v : VersionReference.Request) => (text v.provider,text v.names.1,v.hash,v.hidden)))
  return reprStr (old.map (·.map fun (k,n)=>(k,text n)),fresh.map (·.map fun (k,n)=>(k,text n)),render a,render b)
def verify : IO Unit := do
  let src ← IO.FS.readBinFile "pkg/one"
  for (f,s) in [("out-one-0",false),("out-one-1",true)] do
    let fresh ← IO.FS.readBinFile f
    IO.println (← IO.ofExcept (report src fresh s))
#eval verify
