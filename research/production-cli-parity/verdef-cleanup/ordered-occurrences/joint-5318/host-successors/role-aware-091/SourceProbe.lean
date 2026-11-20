import CertifiedWitness
open Patchelf.Research.SourceStage
#eval show IO Unit from do
  let some file ← IO.getEnv "ELF_INPUT" | throw (IO.userError "expected ELF_INPUT")
  let bytes ← IO.FS.readBinFile file
  match JointOrdinary.read bytes (ByteArray.mk #[0xff]) with
  | .error e => IO.println ("refused "++e)
  | .ok _ => IO.println "source admission succeeded"
