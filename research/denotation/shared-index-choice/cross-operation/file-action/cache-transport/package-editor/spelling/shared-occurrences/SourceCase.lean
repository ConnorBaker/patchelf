import SpellingFileSource
open Patchelf Elf CLI ClassView StoredNeeded

def main (argv : List String) : IO Unit := do
  let extra :: literal := argv | throw (IO.userError "THIRD-SUBSCRIBER ARGV...")
  let .files args ← parseFlagArgs literal {} | throw (IO.userError "expected a file action")
  let [src] := args.files.toList | throw (IO.userError "expected one original")
  let some dst := args.value "--output" | throw (IO.userError "expected a named destination")
  let ids := [(25,47),(25,50)] ++ (if extra == "yes" then [(25,79)] else [])
  let original ← IO.FS.readBinFile src
  match PrivateSpellingPublication.fromOriginal original args.replacements ids dst with
  | .error why => IO.println s!"refused {why}"
  | .ok proof =>
    let result ← IO.FS.readBinFile dst
    unless result == proof.out do throw (IO.userError "published bytes differ from original-file certificate")
    IO.println "certified"
