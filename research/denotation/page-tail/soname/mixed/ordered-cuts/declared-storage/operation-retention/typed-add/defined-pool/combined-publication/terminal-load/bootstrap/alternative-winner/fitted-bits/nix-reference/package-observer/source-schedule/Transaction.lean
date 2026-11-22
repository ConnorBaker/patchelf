import Apply

def main (args : List String) : IO Unit := do
  let [src,dest,text,key,va,mask] := args | throw (IO.userError "source destination request hash VA mask")
  SourceWindow.publish src dest text.toUTF8 key.toUTF8 va.toNat! mask.toNat!.toUInt8
