import CertifiedWitness
open Patchelf.Research.SourceStage.JointOrdinary Patchelf.Research.ProductionInsertion

#eval show IO Unit from do
  let some file ← IO.getEnv "REVIEW_SOURCE" | throw (IO.userError "expected source")
  let some label ← IO.getEnv "REVIEW_CASE" | throw (IO.userError "expected case")
  let some dest ← IO.getEnv "REVIEW_OUT" | throw (IO.userError "expected output")
  let raw : ByteArray := match label with
    | "invalid" => ⟨#[122,255]⟩
    | "genuine" => "z�".toUTF8
    | "literal" => "$ORIGIN/lib".toUTF8
    | "nul" => ⟨#[122,0,255]⟩
    | _ => ⟨#[]⟩
  let src ← IO.FS.readBinFile file
  let ⟨a,b⟩ ← IO.ofExcept (stringViews src)
  let j ← IO.ofExcept (read src raw)
  let out := (emit j).val
  let ⟨c,d⟩ ← IO.ofExcept (stringViews out)
  unless a == b && c == d && c == a.push (29,raw) do throw (IO.userError "projection mismatch")
  unless (Patchelf.Elf.validateBytes out).isOk do throw (IO.userError "typed validation failed")
  IO.FS.writeBinFile dest out
  IO.println s!"refs={a.size}=>{c.size}"
