import PrefixPublication
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
def main (args : List String) : IO Unit := do
  let [path,arg,mode,expected,dest] := args | throw (IO.userError "source operand mode expected destination")
  let opts : Options := {outputPath:=some dest}
  let a := PrefixAdd.args arg.toUTF8 dest path
  let out ← IO.FS.readBinFile expected
  for _ in [:5] do
    let start ← IO.monoMsNow
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let cur ← IO.ofExcept (v.section src ".dynamic")
    let old := (⟨cur.addr,cur.file.len⟩ : Span)
    let roots := (← IO.ofExcept (active v src)).flatMap fun (p,rs) =>
      (List.range rs.length).flatMap fun j =>
        (if cur.addr==0x3fe18 then [old] else [⟨0x3fe18,416⟩,old]).map (fun s => (p,j,s))
    if mode=="qualification" then
      let o ← IO.ofExcept (publication src arg.toUTF8 dest path roots)
      commitPrepared a opts ⟨path⟩ src (emit src o.q.ws,none)
    else
      flagFile a opts ⟨path⟩ []
    let actual ← IO.FS.readBinFile dest
    unless actual==out do throw (IO.userError "output mismatch")
    if mode != "qualification" then
      for (p,j,s) in roots do
        let v ← IO.ofExcept (EarlierRoot.observe src p j s)
        unless (← IO.ofExcept (EarlierRoot.observe actual p j s))==v do throw (IO.userError "root mismatch")
    IO.println ((← IO.monoMsNow)-start)
