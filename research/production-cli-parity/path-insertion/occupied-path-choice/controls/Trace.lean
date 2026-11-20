import QualifiedOccupied
import CertifiedWitness
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research
#eval show IO Unit from do
  let some dir ← IO.getEnv "TRACE_CASES" | throw (IO.userError "inputs")
  let dir := System.FilePath.mk dir
  for name in ["complete-terminator","partial-padding","split-padding","both-short","both-spare","unequal-spare","original","records","opaque","callback"] do
    let src ← IO.FS.readBinFile (dir / name)
    IO.println s!"{name} available={repr ((OccupiedPath.available src (ByteArray.mk #[255])).map fun _ => ())}"
    let c ← IO.ofExcept (OccupiedPath.normalize src)
    IO.FS.writeBinFile (dir / (name++".normalized")) c
    IO.println s!"{name} normalize={repr (retainRuntimeRelocations src c)}"
    match SourceStage.JointOrdinary.read c (ByteArray.mk #[255]) with
    | .error why => IO.println s!"{name} refused={why}"
    | .ok j =>
      let out := (SourceStage.JointOrdinary.emit j).val
      IO.FS.writeBinFile (dir / (name++".candidate")) out
      IO.println s!"{name} checked={repr (retainRuntimeRelocations c out)} original={repr (retainRuntimeRelocations src out)}"
