import Editor.SearchPath
open Editor.SearchPath

def inputs (kind : String) (i : Nat) : ByteArray := Id.run do
  let suffix := (toString i).toUTF8
  let repeated (s : String) (n : Nat) := (String.join (List.replicate n s)).toUTF8
  return match kind with
    | "one" => "/usr/lib".toUTF8 ++ suffix
    | "early" => "/found:".toUTF8 ++ repeated "/a/typically/long/directory:" 32 ++ suffix
    | "nix" => repeated "/nix/store/23456789abcdefghijklmnopqrstuvwx-provider/lib:" 8 ++ suffix
    | _ => repeated "/nix/store/23456789abcdefghijklmnopqrstuvwx-provider/lib:" 256 ++ suffix

def main (args : List String) : IO Unit := do
  let kind := args.headD "one"
  let rounds := (args[1]?.bind String.toNat?).getD 1000
  let paths := (Array.range 13).map (inputs kind)
  let mut answer := 0
  let begin ← IO.monoNanosNow
  for i in [:rounds] do
    let dirs := components paths[i%paths.size]! true
    if kind == "early" then answer := answer + ((dirs.find? (· == "/found".toUTF8)).getD .empty).size
    else answer := answer + dirs.foldl (fun n dir => n + dir.size) 0
  let now ← IO.monoNanosNow
  IO.println s!"{now-begin} {answer}"
