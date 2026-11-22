import Occurs
open Patchelf Elf ClassView CLI
def main (args : List String) : IO UInt32 := do
  let [mode,clobber,src,out] := args | return 2
  let care := FileConsumer.retain "declared package object" fun b => do
    let some roles ← pathNameSource b | throw "no dynamic roles"
    MappedPathSet.initialObjectsAt b roles
  let deny : FileConsumer := ⟨"veto",fun _ _ => .error "package veto"⟩
  let flags := (if clobber == "bare" then [] else ["--no-clobber-old-sections"]) ++
    ["--set-rpath","sampled","--output",out,src]
  let offer : StoredAlternative := fun b text => do
    if mode == "fail" then throw "constructor failure"
    if mode == "none" then return none
    let raw ← alt b text
    if mode == "damage" then return some (raw.set! 120 91)
    return some raw
  runFlags flags true (fun _ => if mode == "veto" then [care,deny] else [care])
    (fun _ => if mode == "default" then none else some offer)
