import Compat
import Local
open Editor Header Acquisition

def main (args : List String) : IO Unit := do
  let [path,pos,size,count,site,kind] := args | throw (IO.userError "expected file, position, length, count, edit and family")
  let b ← IO.FS.readBinFile path
  let f := format b
  let p := pos.toNat!
  let n := count.toNat!
  let len := size.toNat!
  let definition := kind == "def"
  let ws : Writes := [(site.toNat!,⟨#[253]⟩)]
  for (name,q) in [("original",LegacyVersions.wordQuery f b.size p len n definition),("staged",Versions.wordQuery f b.size p len n definition)] do
    let result := q.run.run b
    let spans := (q.run.spans b).map (fun a => (a.pos,a.len))
    IO.println s!"{name} {repr result}; {repr spans}; permits {Fit.Local.permits q.run b ws}"
  let structural := (Versions.sites f b.size p len n definition).run
  IO.println s!"sites {repr ((structural.spans b).map fun s => (s.pos,s.len))}; permits {Fit.Local.permits structural b ws}"
