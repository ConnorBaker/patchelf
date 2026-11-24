import Stored
open Editor Header Dynamic StoredPath
open private image Image.pool Image.references Image.has Image.dynamic Image.active from Editor.Dynamic
open private atIndex stored from Editor.StringPool

def main (args : List String) : IO Unit := do
  let [file, spelling] := args | throw <| IO.userError "source spelling"
  let src ← IO.FS.readBinFile file
  let path := spelling.toUTF8
  let v ← IO.ofExcept (image src)
  let _ ← IO.ofExcept (Image.references v src)
  let some hit := atIndex (Image.pool v) path 0 <|> stored (Image.pool v) path | throw <| IO.userError "unavailable original spelling"
  let (s,t) ← IO.ofExcept (prefixSite src (worlds v))
  let rows ← IO.ofExcept (wordsIn (format src) (s.entry.file.bytes src))
  let old ← IO.ofExcept (cellAt (format src) ((Image.dynamic v).file.bytes src) (Image.active v).length)
  unless !Image.has v 15 && !Image.has v 29 && !cacheMarker src && !path.data.contains 0 &&
    rows.getLast? == some old && old.1 == 0 do throw <| IO.userError "original observation"
  let added := [(29,hit.val)]
  let perm := fun cut => prefixPermission src t.2 s.table.2 s.entry rows added
    (prefixPayload src s.entry rows added cut) (worlds v) cut
  let _ ← IO.ofExcept (perm (rows.length-1))
  IO.println s!"{hit.val}: terminal authorized, front {repr (perm 0)}"
