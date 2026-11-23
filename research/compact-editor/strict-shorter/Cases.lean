import Change
open Editor

def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    for path in ["/bin/x","/bin/yy","/bin/zzzzzz"] do
      let arg := path.toUTF8
      let actual := Interpreter.set src arg
      match Source.shorter src arg with
      | .error msg => IO.println s!"{f} {path} source refused {msg}"
      | .ok ⟨certified,_⟩ =>
        unless actual.toOption == some certified do throw (IO.userError "certified file differs from public SET")
        IO.println s!"{f} {path} source admitted"
      match actual with
      | .error msg => IO.println s!"  public refused {msg}"
      | .ok out =>
        let site ← IO.ofExcept (Interpreter.site out)
        unless [Interpreter.named,Interpreter.printName,Interpreter.runtime,Interpreter.mappedName].all
            (fun read => (read out).toOption == some arg) do throw (IO.userError "fresh reading failed")
        IO.println s!"  public offset={site.entry.file.pos} size={site.entry.file.len}"
        IO.FS.writeBinFile (f ++ "." ++ toString arg.size) out
