import Source
open Patchelf Elf ClassView I386Insertion
private def get (x : Except String α) : IO α := match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)
private def inspect (label : String) (src text : ByteArray) : IO Unit := do
  let v ← get (view src)
  let dyn ← get (v.section src ".dynamic")
  let pool ← get (v.section src ".dynstr")
  let rows ← get (v.format.rows src dyn.file)
  let absent := !(rows.any fun r => pathTag r.1)
  let payload := pool.file.bytes src ++ text.push 0
  let m : Move := ⟨7,pool,⟨1336,payload.size⟩,134513976,payload⟩
  let resources := (qualify v.format src dyn.file rows 29 pool.file.len 1336 4096 m).isOk
  let preflight := !text.isEmpty && absent && (v.format.checkSpare src dyn.file rows.size).isOk
  let target := insertPath src text false none 4096 false
  let mut freshCount := 0
  let mut path := false
  let mut identity := false
  let mut roleCheck := false
  let mut roleCount := 0
  if let .ok out := target then
    let tv ← get (view out)
    let td ← get (tv.section out ".dynamic")
    let trs ← get (tv.format.rows out td.file)
    let refs ← get (tv.dynamicStrings out)
    freshCount := trs.size
    let visible := (StringTable.findNullFrom text 0 0).getD text
    path := refs.filter (fun r => pathTag r.1) == (if text.isEmpty then #[] else #[(29,visible)])
    identity := out==src
    let before ← get (v.stringRoles src)
    let after ← get (tv.stringRoles out)
    roleCount := before.length
    roleCheck := (checkPathRoleRequest before after (some (29,text)) []).isOk
  IO.println s!"{label}: resource={resources} branch={preflight} setter={target.isOk} freshRows={freshCount} path={path} identity={identity} roleCheck={roleCheck} roles={roleCount}"
  if label=="ordinary" || label=="counted" then
    unless resources && preflight && target.isOk && path && roleCheck && freshCount==25 do throw (IO.userError "positive failed")
  if label=="empty" then
    unless !preflight && target.isOk && identity do throw (IO.userError "empty identity failed")
  if label=="one-path" || label=="two-paths" then
    unless !preflight && !target.isOk do throw (IO.userError "pathful branch delimiter failed")
  if label=="spare-conflict" then
    unless !resources && !preflight && !target.isOk do throw (IO.userError "spare conflict failed")
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected original file")
  let src ← IO.FS.readBinFile file
  inspect "ordinary" src "$ORIGIN/libs".toUTF8
  inspect "counted" src ⟨#[88,0,89]⟩
  inspect "empty" src ByteArray.empty
  let f : Format := ⟨false,false⟩
  let one ← get (f.put src f.dynamic 1348 .tag 29)
  let one ← get (f.put one f.dynamic 1348 .value 0)
  inspect "one-path" one "$ORIGIN/libs".toUTF8
  let two ← get (f.put one f.dynamic 1356 .tag 15)
  let two ← get (f.put two f.dynamic 1356 .value 0)
  inspect "two-paths" two "$ORIGIN/libs".toUTF8
  let bad ← get (f.put src f.dynamic (1348+25*8) .tag 1)
  inspect "spare-conflict" bad "$ORIGIN/libs".toUTF8
