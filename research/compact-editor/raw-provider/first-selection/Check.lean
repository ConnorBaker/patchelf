import Read
open Editor.SearchPath FirstProvider

/-- Apply the finite filesystem observations used by the theorem to a linked package. -/
def main : List String → IO Unit
  | file :: old :: expected :: names => do
    let src ← IO.FS.readBinFile file
    let path := old.toUTF8
    let needed := names.map String.toUTF8
    let dirs := directories path
    unless components path true == dirs do throw <| IO.userError "original component disagreement"
    let queries := dirs.flatMap fun d => needed.map (fun n => d.push 47 ++ n)
    let found ← queries.eraseDups.filterM (provider src)
    let out : ByteArray := shrink (m := Id) found.contains path needed []
    unless out == expected.toUTF8 do throw <| IO.userError "render differs from public file"
    for n in needed do
      let eligible := fun (d : ByteArray) => found.contains (d.push 47 ++ n)
      unless (dirs.find? eligible == (directories out).find? eligible) do
        throw <| IO.userError "first provider changed"
    IO.println s!"original spelling, pure shrink and {needed.length} first-provider readings agree"
  | _ => throw <| IO.userError "usage: Check original old-path expected-path needed..."
