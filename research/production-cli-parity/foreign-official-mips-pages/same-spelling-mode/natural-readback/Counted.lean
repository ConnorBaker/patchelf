import OriginalTables
open Patchelf.Elf ClassView
def counted : IO Unit := do
  let some p ← IO.getEnv "MODE_ORIGINAL" | throw (IO.userError "missing input")
  let src ← IO.FS.readBinFile (System.FilePath.mk p)
  for text in [ByteArray.empty,⟨#[0,81]⟩,"/nonexistent".toUTF8,("/nonexistent".toUTF8.push 0).push 81] do
    for tag in [15,29] do
      let result := (ModeWitness.acquire src text tag).map (fun s => s.roles.length)
      IO.println s!"{text.data} {tag} {repr result}"
  let p := ⟨#[0,0xff,0]⟩
  for rs in [#[(15,1),(1,99)],#[(1,99),(29,1)],#[(29,1),(777,999),(14,0)]] do
    IO.println s!"old={repr (refStrings p rs)} converted={repr (refStrings p (rs.map (fun (k,i) => if pathTag k then (29,i) else (k,i))))}"
#eval counted
