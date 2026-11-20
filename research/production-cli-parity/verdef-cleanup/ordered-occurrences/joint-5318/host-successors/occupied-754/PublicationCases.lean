import CertifiedWitness
open Patchelf.Elf.ClassView Patchelf.Research.SourceStage.JointOrdinary
#eval show IO Unit from do
  let some dir ← IO.getEnv "ELF_FIXTURES" | throw (IO.userError "ELF_FIXTURES")
  let some dest ← IO.getEnv "ELF_OUTPUT" | throw (IO.userError "ELF_OUTPUT")
  for name in ["absent-both","no-pt-dynamic","zero-dynamic-extent","empty-plt","unaligned-plt",
      "dangling-plt","partial-terminator","complete-terminator","partial-padding","split-padding"] do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk dir / name)
    match read bytes (ByteArray.mk #[0xff]) with
    | .error e => IO.println s!"{name}: refused {e}"
    | .ok packet =>
      let target := (emit packet).val
      let srcRoles ← IO.ofExcept (runtimeRelocations bytes)
      let dstRoles ← IO.ofExcept (runtimeRelocations target)
      unless srcRoles == dstRoles do throw (IO.userError name)
      let _ ← IO.ofExcept (retainRuntimeRelocations bytes target)
      IO.FS.writeBinFile (System.FilePath.mk dest / name) target
      IO.println s!"{name}: published {srcRoles.2.size} retained roles"
