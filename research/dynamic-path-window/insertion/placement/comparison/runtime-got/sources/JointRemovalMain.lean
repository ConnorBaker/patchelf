import StrippedGOTAdmission
open ElfDenotation Growth

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match read : DirectBoundary.readBoundary src with
  | .error e => throw (IO.userError e)
  | .ok before =>
    match StrippedRemoval.admit before with
    | .error e => throw (IO.userError e)
    | .ok path =>
      match StrippedRemoval.admitRuntimeGOT before path.kept.length with
      | .error e => throw (IO.userError e)
      | .ok got =>
        have useful := StrippedRemoval.remove_runtime_useful read path.proof got.property.1 got.property.2
        match ran : StrippedRemoval.remove src with
        | .error _ => False.elim (by
          obtain ⟨_,_,_,_,_,success,_⟩ := useful
          simp [ran] at success)
        | .ok dst =>
          IO.FS.writeBinFile output dst.toByteArray
          IO.println "literalJoint=certified;publicRemove=ok;pathMeaning=None;optionalGOT=retained"
