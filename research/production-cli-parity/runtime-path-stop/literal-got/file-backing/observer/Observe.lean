import Lean.Data.Json
import Patchelf.Elf.ClassPathSlot
import Patchelf.Elf.RuntimePathStop
import Patchelf.Elf.PrintedRunpath
import Patchelf.Elf.MappedVersym
open Lean Patchelf.Elf Patchelf.Elf.ClassView

private def bytes (b : ByteArray) := b.data.map UInt8.toNat
private def val (rows : Array (Nat × Nat)) (k : Nat) :=
  dynamicValue rows k "ambiguous DYNAMIC coordinate" "missing DYNAMIC coordinate"

private def world (v : View) (src : ByteArray) (got : ClassView.Section) (n : Nat) : Except String Json := do
  let rows := (List.range v.segments.size).map (fun i => v.format.field src v.format.program (v.phBase i))
  let layers := (rows.filter (fun p => p .kind == 1)).map (loadPages n)
  let [ph] ← phtOrigins v.pht layers [glibcPhtAddress v.pht rows layers] | throw "PHT origin"
  let (dyn,active) ← v.mappedDynamic src layers ph
  let (_,pool) ← v.mappedPool src layers active
  let role ← MappedVersym.observeRows v src layers dyn active pool
  let hash ← v.runtimeBytes (some layers) src (← val active 4) 8
  let gotData ← v.runtimeBytes (some layers) src got.addr 16
  let some atGot := pageOrigin layers ⟨got.addr,16⟩ | throw "missing mapped GOT"
  let some atDyn := pageOrigin layers ⟨dyn,16⟩ | throw "missing mapped DYNAMIC"
  let mac ← (rows.filter fun p => p .kind == 0x60000042).mapM fun p => do
    let mapped ← v.runtimeBytes (some layers) src (p .address) (p .fileSize)
    return (p .offset,p .address,bytes mapped)
  let symbols := role.names.map (·.map bytes)
  let f := v.format
  return Json.mkObj [("page",toJson n),("phoff",toJson ph),("dynamicVA",toJson dyn),
    ("dynamicOffset",toJson atDyn),("mappedOpaque",toJson mac),("gotOffset",toJson atGot),("rows",toJson active),
    ("gotWords",toJson [f.read gotData 0 8,f.read gotData 8 8]),("symbols",toJson symbols),
    ("sysvCounts",toJson [f.read hash 0 4,f.read hash 4 4]),("symbolRecords",toJson (bytes role.symbols)),
    ("objects",toJson (role.objects.map fun (s,b) => (s.pos,s.len,bytes b)))]

private def observation (src : ByteArray) : Except String Json := do
  let v ← view src
  let r ← RuntimePathStop.read src
  let got ← v.section src ".got"
  let dynsym ← v.section src ".dynsym"
  let some syPool := v.sections[dynsym.link]? | throw "invalid dynsym link"
  let names ← StoredRunpath.names v.format (dynsym.file.bytes src) (syPool.file.bytes src)
  let syms := (v.section src ".symtab").toOption
  let stat := syms.map (fun s => bytes (s.file.bytes src))
  let linked ← v.format.rows src r.head.dyn.file
  let linkedRefs ← refStrings (r.head.pool.file.bytes src) linked
  let nominalRefs ← refStrings (r.runtimePool.bytes src) r.rows.toArray
  let refs := fun (xs : Array (Nat × ByteArray)) => xs.map (fun (k,b) => (k,bytes b))
  let paths ← PrintPath.read src
  let opaq ← osPathPayloads src
  let pageObservations ← [4096,16384,65536].mapM (world v src got)
  return Json.mkObj [("linkedRows",toJson linked),("linkedRefs",toJson (refs linkedRefs)),
    ("runtimeRows",toJson r.rows),("runtimeRefs",toJson (refs nominalRefs)),("print",toJson (paths.map bytes)),
    ("linkedDynamic",toJson [r.head.dyn.addr,r.head.dyn.file.pos,r.head.dyn.file.len]),
    ("linkedGot",toJson [got.addr,got.file.pos,v.format.read src got.file.pos 8,v.format.read src (got.file.pos+8) 8]),
    ("linkedDynNames",toJson (names.map (·.map bytes))),("staticSymbolRecords",toJson stat),
    ("opaque",toJson (opaq.map (fun (k,s) => (k,bytes s.toByteArray)))),("worlds",toJson pageObservations)]

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let fields ← IO.ofExcept (observation src)
    IO.println (Json.mkObj [("file",toJson file),("observation",fields)]).compress
