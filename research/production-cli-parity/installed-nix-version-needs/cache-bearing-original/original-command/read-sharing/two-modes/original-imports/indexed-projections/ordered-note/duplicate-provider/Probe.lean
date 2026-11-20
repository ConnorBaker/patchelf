import FinalVersions
open Patchelf.Elf ClassView StoredNeeded
open PathVersionNeeds
def verdict {α} : Except String α → String
  | .ok _ => "ok"
  | .error e => e

def main (args : List String) : IO Unit := do
  let [dir,cell,_,changed] := args | throw (IO.userError "expected directory and three coordinates")
  let cell := cell.toNat!
  let changed := changed.toNat!
  let src ← IO.FS.readBinFile (dir ++ "/original")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no original roles")
  let m ← IO.ofExcept (atSource src s)
  let imp ← IO.ofExcept (importsAt src s m)
  IO.println s!"original section provider rows: {m.1.map (·.map (fun d => String.fromUTF8! d.1))}; world role counts: {m.2.map (·.2.length)}; imports per role: {imp.map (·.2.map (·.size))}"
  for tag in ["original","same","different"] do
    let out ← IO.FS.readBinFile (dir ++ "/" ++ tag)
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "no emitted roles")
    let n ← IO.ofExcept (atSource out t)
    let ni ← IO.ofExcept (importsAt out t n)
    let ix : Span × ByteArray := (⟨cell,4⟩,out.extract cell (cell+4))
    let ws : Words := if tag == "original" then [] else if tag == "same" then [ix] else [(⟨changed,1⟩,out.extract changed (changed+1)),ix]
    unless emit src ws == out do throw (IO.userError "fixture mismatch")
    if h : Licensed src ws [] then
      let sec := CacheRoles.sectionResult src ws s.view t.view h
      let cert := CacheVersions.certifyWords src ws h s t
      let expected := tag != "different"
      let certStatus := if tag == "original" then "ok" else "changed linked VERNEED provider index"
      let checkStatus := if expected then "ok" else "retained version requirements changed"
      unless (m.1 == n.1) == expected && (m.2 == n.2) == expected && (imp == ni) == expected &&
          verdict (check src s out t) == checkStatus && verdict sec == certStatus && verdict cert == certStatus &&
          decide (Licensed src ws [⟨cell,4⟩]) == (tag == "original") do
        throw (IO.userError s!"unexpected reader or certificate outcome for {tag}")
      IO.println s!"{tag} linked={m.1 == n.1} mapped={m.2 == n.2} imports={imp == ni} versionCheck={verdict (check src s out t)} sectionCert={verdict sec} fullCert={verdict cert} preservedIndex={decide (Licensed src ws [⟨cell,4⟩])} provider={n.1.map (·.map (fun d => String.fromUTF8! d.1))}"
    else throw (IO.userError "unlicensed fixture")
