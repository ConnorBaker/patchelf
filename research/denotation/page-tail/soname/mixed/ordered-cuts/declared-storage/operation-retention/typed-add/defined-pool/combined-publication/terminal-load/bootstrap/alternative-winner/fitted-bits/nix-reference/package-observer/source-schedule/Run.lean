import Apply
open Patchelf.CLI

def main (argv : List String) : IO UInt32 := do
  let mode::src::dest::text::key::va::mask::[] := argv | return 2
  let bytes := key.toUTF8
  let context := SourceWindow.observers va.toNat! mask.toNat!.toUInt8 bytes
  let goal := fun original requested => SourceWindow.proposal original requested bytes va.toNat! mask.toNat!.toUInt8
  let registered := if mode == "veto" then context ++ [⟨"independent veto",fun _ _ => .error "package veto"⟩] else context
  runFlags ["--set-rpath",text,"--output",dest,src] true
    (fun _ => if mode == "default" then [] else registered)
    (fun _ => if mode == "fallback" || mode == "veto" then some goal
      else if mode == "unused" then some (fun _ _ => .error "unexpected alternative") else none)
