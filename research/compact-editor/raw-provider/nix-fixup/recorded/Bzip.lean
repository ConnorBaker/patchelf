import Recorded
def main (args : List String) : IO Unit := do
  let path :: prefixes :: rest := args | throw (IO.userError "path, prefix, and eligible absolute filenames required")
  let ns := ["libbz2.so.1.0", "libc.so.6", "ld-linux-aarch64.so.1"].map String.toUTF8
  let (target, calls) := Recorded.answer (fun p => rest.contains (String.fromUTF8! p)) path.toUTF8 ns
    (if prefixes.isEmpty then [] else [prefixes.toUTF8])
  IO.println (String.fromUTF8! target)
  for (p,b) in calls do IO.println (toString b ++ " " ++ String.fromUTF8! p)
