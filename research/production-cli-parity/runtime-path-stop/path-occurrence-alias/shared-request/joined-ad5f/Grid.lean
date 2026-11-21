import Patchelf.CLI.Flags
open Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [root, output] := args | throw (IO.userError "expected fixture and output directories")
  for (folder,file) in [("fixtures","soname-disjoint"),("fixtures","soname-shared"),
      ("fixtures","inactive-shared"),("fixtures","inactive-disjoint"),
      ("pairs","app-29-15"),("pairs","app-15-29"),("pairs","app-15-15"),("pairs","app-29-29")] do
    let src := s!"{root}/{folder}/{file}"
    for (label,raw) in [("same","$ORIGIN/one".toUTF8),("short","$ORIGIN/new".toUTF8),
        ("growing","$ORIGIN/new/../new".toUTF8),("leading",ByteArray.mk #[0,120]),
        ("interior",ByteArray.mk #[97,0,120])] do
      for force in [false,true] do
        let mut input := src
        for pass in [false,true] do
          let activeForce := if pass then !force else force
          let text := if pass then "$ORIGIN/new".toUTF8 else raw
          let out := s!"{output}/{file}-{label}-{force}-{pass}"
          let flags := if activeForce then ["--force-rpath"] else []
          let a : FlagArgs := {flags, values := [("--set-rpath", .inr text),("--output", .inl out)], files := #[input]}
          try
            flagFile a {forceRpath := activeForce, outputPath := some out} input
            IO.println s!"{file} {label} {force} {pass} OK"
            input := out
          catch err =>
            IO.println s!"{file} {label} {force} {pass} {err}"
            break
