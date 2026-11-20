import Patchelf.Elf.MappedPathSet
import Std.Data.HashSet
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace PoolReview
def hashed (pool : ByteArray) (names : List ByteArray) : List Span := Id.run do
  if names.any (·.data.contains 0) then return spellingReads pool names
  let names : Std.HashSet ByteArray := .ofList names
  let mut stop := pool.size
  let mut spans := [Span.mk 0 1]
  for j in [:pool.size] do
    let i := pool.size - (j+1)
    if pool[i]! == 0 then stop := i
    if stop < pool.size && names.contains (pool.extract i stop) then
      spans := ⟨i,stop+1-i⟩::spans
  return spans

def mask (size : Nat) (spans : List Span) : ByteArray := Id.run do
  let mut frozen := ByteArray.mk (Array.replicate size 0)
  for s in spans do
    for p in [s.pos:min size (s.pos+s.len)] do frozen := frozen.set! p 1
  return frozen

def slot (pool text : ByteArray) (names : List ByteArray) (extra : List Span := []) : Option Nat := Id.run do
  let frozen := mask pool.size (hashed pool names ++ extra)
  let bytes := text.push 0
  for i in [:pool.size + 1 - bytes.size] do
    let mut fits := true
    for j in [:bytes.size] do
      if frozen[i+j]! != 0 && pool[i+j]! != bytes[j]! then
        fits := false
        break
    if fits then return some i
  return none
def plan (protect : ByteArray → PathNameSource → Except String (List Span)) (src : ByteArray) (source : PathNameSource) (text : ByteArray)
    (force : Bool) : Except String (StoredNeeded.Words × List Span) := do
  need (supported source true) "short spelling requires supported consumers"
  let (versionNames,versionReads) ← versionResources src source
  let v := source.view
  let objectReads := (← protect src source) ++ versionReads
  let mut words := []
  for (_,roles) in source.worlds do
    for role in roles do
      let addr ← dynamicValue role.rows 5 "ambiguous pool" "missing pool"
      let pool ← v.runtimeOrigin (some role.layers) src addr role.pool.size
      let some index := slot role.pool text (versionNames ++ roleNames source role false) (relativeReads pool objectReads) | throw "no reusable runtime spelling"
      words := (⟨pool.pos+index,text.size+1⟩,text.push 0)::words
  for role in source.linked do
    for dyn in v.sections do
      if dyn.kind == 6 && dyn.file == role.extent then
        let some pool := v.sections[dyn.link]? | throw "invalid linked string pool"
        let some index := slot role.pool text (versionNames ++ roleNames source role false) (relativeReads pool.file objectReads) | throw "no reusable linked spelling"
        words := (⟨pool.file.pos+index,text.size+1⟩,text.push 0)::words
  need (!words.isEmpty) "no reusable spelling"
  let p ← prepare src source (if force then 15 else 29) false
  return (words,p.reads ++ objectReads)

end PoolReview
