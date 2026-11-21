import NominalExclusion
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (files : List String) : IO Unit := do
  let b ← IO.FS.readBinFile files.head!
  for text in ["VER_2","choice"].map String.toUTF8 do
    let ps := [("libchoice.so".toUTF8,text)]
    let req := some (29,"$ORIGIN/a".toUTF8)
    let _ ← IO.ofExcept (Mixed.nominalInadequate b ps req)
    let some s ← IO.ofExcept (elect b) | throw (IO.userError "missing source role")
    let ⟨nom,_⟩ ← IO.ofExcept (storedPlan b ps)
    let mut repairs : Words := []
    for r in s.roles do
      for e in r.requirements do
        let name := rename ps e.provider
        let some code := e.site.choose (name,name) | throw (IO.userError "missing version index")
        repairs := (e.site.word,encode s.view.format 4 code) :: repairs
    let _ ← IO.ofExcept (Mixed.staysOld b (nom ++ repairs) ps req)
    let before ← IO.ofExcept (foreignStored b ps)
    let repaired ← IO.ofExcept (repair b before s ps)
    unless repaired == emit b (nom ++ repairs) do throw (IO.userError "repair differs from original planned fields")
    IO.println s!"{String.fromUTF8! text}: certified refusal of stored schedule and of stored+provider-word schedule; actual repair equals latter"
