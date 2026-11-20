import CertifiedWitness
open Patchelf.Research.SourceStage.JointOrdinary
open Patchelf.Research.ProductionInsertion
#print axioms native_public_bytes
#print axioms native_public
#print axioms emit_retained
#eval show IO Unit from do
  for (label,source) in [("true","true.source"),("apt","apt.source")] do
    let src ← IO.FS.readBinFile source
    for (name,raw) in [("invalid",ByteArray.mk #[122,255]),("replacement","z�".toUTF8),("text","$ORIGIN/lib".toUTF8),("nul",ByteArray.mk #[122,0,255])] do
      match read src raw with
      | .error why =>
        if name ≠ "nul" then throw (IO.userError why)
        IO.println s!"{label}/{name} refused: {why}"
      | .ok j =>
        if name == "nul" then throw (IO.userError "accepted NUL without a proof of prefix semantics")
        let out := emit j
        IO.FS.writeBinFile (label ++ "-" ++ name ++ ".cert") out.val
        IO.println s!"{label}/{name} source qualification accepted, emitted={out.val.size}"
