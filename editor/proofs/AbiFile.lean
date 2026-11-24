import OneInput
open Editor CommandLaw
open private Command options argument fileEdit from Main
namespace OSAbi

def args (keep : Bool) (name file : String) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-os-abi",name,file]

private theorem parsed (keep : Bool) (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) :
    CommandLaw.textOptions start (args keep name file) =
      pure (some (fileCommand (some file) false none false {} false keep (some name))) := by
  have utf : String.fromUTF8? name.toByteArray = some name := by
    simp [String.fromUTF8?,name.isValidUTF8,String.fromUTF8]
  cases keep <;> parseFileOptions plain [args,literal,utf]

/-- For a changed original ABI the file action uses the actual post-read world and writer,
    including its failure diagnostic. Both spellings of the modifier have the same action. -/
theorem changed (keep : Bool) (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (parsedName : Header.parseName name = .ok abi)
    (head : Header.check src = .ok ()) (different : Header.osAbi src ≠ some abi)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr) :
    let out := Header.setOsAbi src abi
    Header.check out = .ok () ∧ Header.osAbi out = some abi ∧
    (∀ i, 7 ≠ i → out.data[i]? = src.data[i]?) ∧
    main (args keep name file) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  obtain ⟨valid,set⟩ := Header.admissible_set head abi
  refine ⟨valid,set,fun _ h => Header.retained _ _ h,?_⟩
  have ne : Header.setOsAbi src abi ≠ src := fun eq => different (eq ▸ set)
  have action : fileEdit src (fileCommand (some file) false none false {} false keep (some name)) =
      pure (some (Header.setOsAbi src abi)) := by
    cases keep <;> simp [fileEdit,fileCommand,head,parsedName,ne,bne,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
  rw [singleCommand _ (by cases keep <;> rfl) file false false none {} keep (some name) none (parsed keep file name plain literal)]
  apply writeResult_of
  simp [-bind_pure_comp,fileAction,bindIO,readFileMode_quiet quiet read,action,pureIO]
end OSAbi
