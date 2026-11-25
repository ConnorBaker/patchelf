import Editor.Dynamic

open Editor.Dynamic

private def result : Except String ByteArray → String
  | .ok _ => "ok"
  | .error reason => reason

def main (args : List String) : IO Unit := do
  let file :: path :: tag :: outputs := args | throw (IO.userError "usage: source path tag [head-file terminal-file]")
  let src ← IO.FS.readBinFile file
  let names := [path.toUTF8]
  let tag := tag.toNat!
  for terminal in [false,true] do
    IO.println (result (prependNames src tag names none terminal))
  IO.println (result (insertKept src tag path.toUTF8 none))
  for (terminal, dst) in [false, true].zip outputs do
    if let .ok out := prependNames src tag names none terminal then IO.FS.writeBinFile dst out
