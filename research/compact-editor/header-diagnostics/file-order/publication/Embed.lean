import Editor.Output
@[extern "editor_write_output"] private opaque previous (p : @& System.FilePath) (b : @& ByteArray) : IO Unit

def main (args : List String) : IO UInt32 := do
  let [api,kind,file] := args | return 2
  let path := System.FilePath.mk file
  let data := "retained spelling".toUTF8
  try
    if api == "direct" then Editor.writeOutput path data else previous path data
    IO.println s!"wrote {file} ({data.size})"
    return if kind == "success" then 0 else 1
  catch e =>
    let matched := match e with
      | .noFileOrDirectory name _ _ => kind == "open" && name == file
      | .resourceExhausted name _ _ => kind == "write" && name == some file
      | _ => false
    IO.println s!"{e}"
    return if matched then 0 else 1
