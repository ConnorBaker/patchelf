import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet

def report (src : ByteArray) : Except String String := do
  let v ← view src
  let ph := fun i => v.format.field src v.format.program (v.phBase i)
  let ls := (List.range v.segments.size).filterMap fun i =>
    if ph i .kind == 1 then some (loadPages 4096 (ph i)) else none
  let [obj] ← objectLocations v src | throw "expected one declared object"
  need (obj.file.isNone && obj.memory.pos == 0x400800 && obj.memory.len == 1) "wrong symbol"
  let origin ← match initialByte ls obj.memory.pos with
    | .zero => pure "zero"
    | .file off => do
      need (off == 2048 && src[off]? == some 0) "expected backed zero at 2048"
      pure s!"file({off})"
    | .missing => throw "missing byte"
  let vals ← objectValues v src ls [obj]
  need (vals == [(obj.table,obj.symbol,none,1,{})]) "actual declared value differs"
  let out ← initialObjects src
  let some s ← pathNameSource src | do
    need (out == ([],[])) "unexpected enrolled static objects"
    return s!"object={obj.table}/{obj.symbol} byte={origin} value=zero(1) public=unenrolled"
  let (linked,worlds) ← initialObjectsAt src s
  need (out == (linked,worlds) && linked.isEmpty && !worlds.isEmpty) "unexpected public meaning"
  for (_,roles) in worlds do
    need (!roles.isEmpty && roles.all (fun (decl,actual) =>
      decl.isEmpty && actual == [(0,obj.symbol,none,1,{})])) "unexpected mapped object"
  return s!"object={obj.table}/{obj.symbol} byte={origin} value=zero(1) public-roles={(worlds.flatMap Prod.snd).length}"

def main (files : List String) : IO Unit := do
  if let ["--check", base, text, candidate] := files then
    let src ← IO.FS.readBinFile base
    let out ← IO.FS.readBinFile candidate
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original")
    let bytes ← IO.ofExcept (check src s text.toUTF8 true out)
    unless bytes == out do throw (IO.userError "different result")
    IO.println "check=ok"
    return
  for f in files do IO.println s!"{f}\t{← IO.ofExcept (report (← IO.FS.readBinFile f))}"
