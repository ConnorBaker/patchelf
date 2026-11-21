import PairedRetention
import MappedPath
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView StoredNeeded I386Image I386Relocations
namespace Fixture
-- Original narrow little-endian field certificates for no-rpath-i386.
-- These addresses are fixture coordinates for evidence, not an additional ELF editor.
def word (pos n : Nat) : Span × ByteArray :=
  (⟨pos,4⟩,⟨Array.ofFn fun i : Fin 4 => (n / 256^i.val).toUInt8⟩)
def plan (src : ByteArray) (tag : Nat) : Except String (Model × DirectRelocations.Rows) := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let rows ← v.format.rows src dyn.file
  let addr := 0x8048538
  let data := pool.file.bytes src ++ "$ORIGIN/libs".toUTF8.push 0
  let move : Move := ⟨7,pool,⟨1336,data.size⟩,addr,data⟩
  let origins := [152,184] ++ ((List.range 19).map fun i => 4804+40*i)
  let ws : Words := [(⟨7,1⟩,⟨#[3]⟩)] ++
    [word 32 (v.sht.pos+4096),word 132 (1336+data.size),word 136 (1336+data.size),
     word 1424 addr,word 1440 data.size,word 1540 tag,word 1544 pool.file.len,
     word 4320 addr,word 4324 1336,word 4328 data.size,word 5664 addr] ++
    origins.map (fun i => word i (v.format.read src i 4+4096))
  let projected := rows.map (fun (t,k) => (t,if t==5 then addr else if t==10 then data.size else k))
  return (⟨src,ws,1336,4096,move,v.format⟩,projected.push (tag,pool.file.len))
def run (src : ByteArray) (force : Bool) (fault : Option Nat) : Except String String := do
  let (p,rows) ← plan src (if force then 15 else 29)
  let ws := match fault with | none => p.ws | some pos => (⟨pos,1⟩,⟨#[src[pos]!+1]⟩)::p.ws
  let p := {p with ws}
  let ⟨frame⟩ ← p.enroll
  let geo ← p.geometry frame
  let ⟨active⟩ ← p.active frame geo rows
  let ⟨refs,_⟩ ← p.mappedPath frame geo rows active
  need (refs.filter (fun r => pathTag r.1)==#[(if force then 15 else 29,"$ORIGIN/libs".toUTF8)]) "mapped path value"
  let _ ← p.relocations frame geo rows active
  let out ← setClassPath (src.set! 7 3) "$ORIGIN/libs".toUTF8 force none 4096 false
  need (out==p.out) "independent actual setClassPath bytes differ from source assignment witness"
  return s!"PHT={geo.origin} DYNAMIC={geo.ext.pos}/{geo.ext.len} actual size={out.size}"
def shadow (src : ByteArray) (off : Nat) : Except String (List Nat × Bool) := do
  let (p,_) ← plan src 29
  let ks := [word 276 1,word 280 off,word 284 0x8048000,word 288 0x8048000,
    word 292 1336,word 296 1336,word 300 4,word 304 4096]
  let p := {p with ws := ks++p.ws}
  let ⟨g⟩ ← p.enroll
  let family := (p.geometry g).isOk
  let actual ← view p.out
  let some pages := actual.i386Pages p.out | throw "no pages on reopened shadow"
  return (← actual.i386ProgramRoles p.out pages,family)
end Fixture
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original")
  let src ← IO.FS.readBinFile file
  for force in [false,true] do
    for q in [none,some 664,some 672] do
      let r := Fixture.run src force q
      IO.println s!"force={force} extra={repr q}: {repr r}"
      match q,r with
      | none,.ok _ => pure ()
      | some _,.error "source-projected record or alignment conflicts with original reader" => pure ()
      | _,_ => throw (IO.userError "unexpected result")
  for (off,expect,allowed) in [(0,52,true),(4096,4148,false)] do
    let r := Fixture.shadow src off
    IO.println s!"shadow={off}: {repr r}"
    unless r.toOption==some ([expect,expect],allowed) do throw (IO.userError "shadow control")
