import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf ClassView

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected case 60")
  let b ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "no roles")
  let some r := s.linked[0]? | throw (IO.userError "no linked role")
  let long := (String.ofList (List.replicate 81 'b')).toUTF8
  let old := "/selected-long".toUTF8
  let fake := {r with rows := #[]}
  let .error "missing selected path index" := PathOccurrences.roleGoal b s.view fake true long false
    | throw (IO.userError "growth bypassed observer index")
  let .ok _ := PathOccurrences.roleGoal b s.view fake true old false
    | throw (IO.userError "equal inspected old index")
  let e := (← ordinaryPathInput {} b).elf
  let some rows := e.dynamic | throw (IO.userError "missing typed rows")
  let some ds := e.dynstr | throw (IO.userError "missing pool")
  let (some i,some j) := ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd true
    | throw (IO.userError "missing elected pair")
  let (some u,some v) := ShrinkPath.occurrences r.strings.zipIdx (·.1.1) Prod.snd true
    | throw (IO.userError "missing elected strings")
  unless (i,j,u,v) == (2,25,2,3) do throw (IO.userError "unexpected ordinals")
  let .ok _ := editPathRows {} e ds rows i (some j) long ⟨.runpath,0⟩
    | throw (IO.userError "writer inspected malformed sharing on growth")
  let .error _ := editPathRows {} e ds rows i (some j) "/s".toUTF8 ⟨.runpath,0⟩
    | throw (IO.userError "short writer skipped original sharing")
  IO.println "typed ordinal 2/25; nine-tag ordinal 2/3; unequal acquisition on growth"
