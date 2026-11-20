import CertifiedWitness
open Patchelf.Research.SourceStage.JointOrdinary
#eval show IO Unit from do
  let some dir ← IO.getEnv "ELF_FIXTURES" | throw (IO.userError "source directory")
  let args := ["complete-terminator","partial-padding","split-padding","both-short","both-spare","unequal-spare","original"]
  for file in args do
    let src ← IO.FS.readBinFile (System.FilePath.mk dir / file)
    IO.println s!"{file} {repr ((read src (ByteArray.mk #[255])).map fun _ => ())}"
