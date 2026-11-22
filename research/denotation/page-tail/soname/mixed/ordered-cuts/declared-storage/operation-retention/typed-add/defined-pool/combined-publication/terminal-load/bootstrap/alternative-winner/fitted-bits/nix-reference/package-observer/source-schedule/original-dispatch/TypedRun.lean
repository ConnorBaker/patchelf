import WindowPolicy
open Patchelf Elf ClassView CLI
def main (argv : List String) : IO UInt32 := do
  let [mode,flag,src,out,text,key,va,mask] := argv | return 2
  let care := FileConsumer.retain "declared package object" fun b => do
    let some s ← pathNameSource b | throw "missing path roles"
    MappedPathSet.initialObjectsAt b s
  let veto : FileConsumer := ⟨"veto",fun _ _ => .error "package veto"⟩
  let registered := if mode == "window" then SourceWindow.observers va.toNat! mask.toNat!.toUInt8 key.toUTF8
    else if mode == "veto" then [care,veto] else [care]
  let offer : StoredAlternative := if mode == "window" then windowChoice va.toNat! mask.toNat!.toUInt8 key.toUTF8
    else if mode == "decline" then fun _ _ _ _ => none else fun _ _ _ _ => some none
  let flags := (if flag == "bare" then [] else ["--no-clobber-old-sections"])++["--set-rpath",text,"--output",out,src]
  runFlags flags true (fun _ => registered) (fun _ => if mode == "default" then none else some offer)
