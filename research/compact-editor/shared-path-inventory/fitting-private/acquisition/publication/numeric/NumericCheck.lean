import NumericCertificate
open Editor Header Dynamic Numeric
open private image Image.strtab Image.pool from Editor.Dynamic

private def check (src : ByteArray) (path : ByteArray) : Except String (List Bool) := do
  let v ← image src
  let i := 37
  let old ← StringPool.lookup (Image.pool v) i
  let raw := StringPool.fillPath old path
  let ws := [((Image.strtab v).file.pos+i,raw)]
  let accepts (proposed : Writes) := [false,true].any fun k => (certificate k v src proposed).isSome
  return [accepts ws, accepts [(464,(Area.mk 464 4).bytes src)], accepts [(464,ByteArray.empty.push 255)]]


def main (args : List String) : IO Unit := do
  let (path,files) := match args with
    | "--set-rpath" :: path :: files => (path,files)
    | files => ("$ORIGIN/new",files)
  for file in files do IO.println (← IO.ofExcept (check (← IO.FS.readBinFile file) path.toUTF8))
