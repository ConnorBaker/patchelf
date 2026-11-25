import ElfTheory.Ident

open ElfTheory.Ident

/-- Read an unmodified executable and ask GNU readelf to interpret a temporary edited copy. -/
def main (args : List String) : IO Unit := do
  let path := args.headD "/usr/bin/true"
  let b ← IO.FS.readBinFile path
  unless HasIdent b do throw <| IO.userError "expected a complete ELF identification"
  let abi : UInt8 := if b[7]! = 9 then 0 else 9
  let version : UInt8 := if b[8]! = 42 then 43 else 42
  let q := setOsAbi abi ++ setAbiVersion version
  let some out := edit? b q | throw <| IO.userError "independent requests failed"
  let retained := setOsAbi b[7]! ++ setAbiVersion version ++ retainOsAbi b
  unless edit? b (setAbiVersion version ++ setOsAbi abi) == some out &&
      edit? b (q ++ retainOsAbi b) == none &&
      edit? b retained == edit? b (setAbiVersion version) &&
      (edit? (b.extract 0 16) q).isSome && edit? (b.extract 0 15) q == none &&
      edit? (b.set! 0 0) q == none do
    throw <| IO.userError "order, retained alias, or source checks failed"
  IO.FS.withTempFile fun handle file => do
    handle.write out
    handle.flush
    let r ← IO.Process.output {cmd := "readelf", args := #["-hW", file.toString], env := #[("LC_ALL", some "C")]}
    let lines := r.stdout.splitOn "\n"
    let os := if abi == 9 then "UNIX - FreeBSD" else "UNIX - System V"
    unless r.exitCode == 0 && lines.any (fun l => l.contains "OS/ABI:" && l.endsWith os) &&
        lines.any (fun l => l.contains "ABI Version:" && l.endsWith (" " ++ toString version)) do
      throw <| IO.userError (r.stdout ++ r.stderr)
    IO.println s!"{path}: GNU readelf read {os}, ABI version {version}; retained byte {b[7]!} rejects OSABI {abi}."
