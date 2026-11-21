import OriginalMode
open Patchelf Elf ClassView
def semanticCheck (src out raw : ByteArray) (tag : Nat) : Except String Unit := do
  let v ← view src
  let w ← view out
  let expected := (← v.dynamicStrings src).map fun (t,n) => if pathTag t then (tag,raw) else (t,n)
  need ((← w.dynamicStrings out)==expected && (← runtimeStrings w out)==expected) "direct or named"
  retainMipsRoles src out (some fun rs => rs.map fun (t,n) => if pathTag t then (tag,raw) else (t,n))
  need ((← mipsPathObjects src)==(← mipsPathObjects out)) "objects"
  need ((← mipsPathVersions src)==(← mipsPathVersions out)) "versions"
  retainRuntimeRelocations src out
  let d ← w.section out ".dynamic"
  let p ← w.section out ".dynstr"
  need (d.kind==6 && p.kind==3 && w.sections[d.link]? == some p) "pool"
  let rs := (← w.format.rows out d.file).filter fun r => pathTag r.1
  let bs := p.file.bytes out
  need (!rs.isEmpty && rs.all (fun (t,i) => t==tag && bs.extract i (i+raw.size+1)==raw.push 0)) "counted path"
def main (args : List String) : IO Unit := do
  let [file,request,tag,fileOut] := args | throw (IO.userError "input request tag output")
  let src ← IO.FS.readBinFile file
  let text := request.toUTF8
  let out ← IO.FS.readBinFile fileOut
  IO.ofExcept (semanticCheck src out text tag.toNat!)
  IO.println ("source long-request route", (Patchelf.Research.Growth.route src text 4096).isOk, "semantic checks", true)
