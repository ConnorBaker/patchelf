import PrefixPublication
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
def main (args : List String) : IO Unit := do
  let [path,arg,mode,expected] := args | throw (IO.userError "source component first/repeat/refusal result")
  let src ← IO.FS.readBinFile path
  let v ← IO.ofExcept (view src)
  let ds ← IO.ofExcept (v.section src ".dynamic")
  let selected ← IO.ofExcept (active v src)
  let spans : List Span := if mode=="repeat" then [⟨0x3fe18,416⟩,⟨ds.addr,ds.file.len⟩] else [⟨ds.addr,ds.file.len⟩]
  let roots : List Root := selected.flatMap fun (page,roles) =>
    (List.range roles.length).flatMap fun ordinal => spans.map (fun span => (page,ordinal,span))
  match publication src arg.toUTF8 "destination" path roots with
  | .error why =>
    unless mode=="refusal" && why==expected do throw (IO.userError why)
    IO.println why
  | .ok o =>
    if mode=="refusal" then throw (IO.userError "unexpected acceptance")
    unless (emit src o.q.ws)==(← IO.FS.readBinFile expected) do throw (IO.userError "different normal file bytes")
    IO.println (String.fromUTF8! o.text,o.r.refs.length,o.q.ws.length,roots.length)
