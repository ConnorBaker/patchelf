import Staged
open CompiledDependencies
def main (args : List String) : IO Unit := do
  for n in args do
    let src ← IO.FS.readBinFile n
    for (name,suf) in [("libfoo.so","foo"),("libbar.so","bar")] do
      match original src name.toUTF8 with
      | .ok p =>
        let dest := n++"-"++suf
        let layout := String.intercalate " / " (p.before.map (fun r => String.intercalate "," (r.map (String.fromUTF8! ·))))
        if ← System.FilePath.pathExists ⟨dest⟩ then
          unless p.out == (← IO.FS.readBinFile dest) do throw (IO.userError "file mismatch")
        IO.println s!"{n} {suf}: source-qualified {p.out.size} bytes; cursor {p.q.pos}; original roles {layout}"
      | .error e => IO.println s!"{n} {suf}: source refusal {e}"
