import Former
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [src, request, dest] := args | throw (IO.userError "SOURCE REQUEST OUTPUT_PREFIX")
  let bytes ← IO.FS.readBinFile src
  let pe ← IO.ofExcept ((parse bytes).mapError parseErrorMessage)
  let raw := request.toUTF8
  let a : FlagArgs := { flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr raw)], files := #[src] }
  let o : Options := { forceRpath := true, outputPath := some ⟨dest⟩ }
  let fake : ElfFile := {pe.elf with sections := #[]}
  let emit (label : String) (r : Except String ByteArray) := do
    match r with
    | .error err => IO.println s!"{label} error {err}"
    | .ok out => IO.println s!"{label} ok {out.size}"; IO.FS.writeBinFile (dest ++ "." ++ label) out
  IO.println s!"named {(pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8).isSome}"
  emit "prior" (BeforePool.separateOrdinaryPool o bytes pe.elf raw)
  emit "current" (separateOrdinaryPool o bytes pe.elf raw)
  emit "oldMissing" (BeforePool.separateOrdinaryPool o bytes fake raw)
  emit "newMissing" (separateOrdinaryPool o bytes fake raw)
  emit "fixed" (moveOrdinaryPool bytes pe.elf raw false)
  emit "adaptive" (moveOrdinaryPool bytes pe.elf raw true)
  if let some r := movedPublication? a o bytes pe.elf raw then emit "moved" (r.map Prod.fst)
  flagFile a o ⟨src⟩
