import OneInput
open Editor CommandLaw
open private Command options argument change from Main
namespace OSAbi

def args (keep : Bool) (name file : String) :=
  (if keep then ["--no-clobber-old-sections"] else []) ++ ["--set-os-abi",name,file]

private theorem parsed (keep : Bool) (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) :
    CommandLaw.textOptions start (args keep name file) =
      pure (some (fileCommand (some file) false none false {} false keep (some name))) := by
  suffices core : CommandLaw.textOptions (fileCommand none false none false {} false keep) ["--set-os-abi",name,file] =
      pure (some (fileCommand (some file) false none false {} false keep (some name))) by
    cases keep <;> exact core
  have utf : String.fromUTF8? name.toUTF8 = some name := by
    simp [String.fromUTF8?,String.toUTF8,name.isValidUTF8,String.fromUTF8]
  simp only [CommandLaw.textOptions,List.map_cons,List.map_nil]
  rw [options]
  simp only [argument,literal,Bool.false_eq_true,ite_false,pure_bind,utf,Option.getD_some]
  exact lastFile file plain false false {} keep (some name)

/-- For a changed original ABI the file action uses the actual post-read world and writer,
    including its failure diagnostic. Both spellings of the modifier have the same action. -/
theorem changed (keep : Bool) (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (parsedName : Header.parseName name = .ok abi)
    (head : Header.check src = .ok ()) (different : Header.osAbi src ≠ some abi)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile file env = .ok src wr) :
    let out := Header.setOsAbi src abi
    Header.check out = .ok () ∧ Header.osAbi out = some abi ∧
    (∀ i, 7 ≠ i → out.data[i]? = src.data[i]?) ∧
    main (args keep name file) w = (do
      try writeOutput file out; return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr := by
  obtain ⟨valid,set⟩ := Header.admissible_set head abi
  refine ⟨valid,set,fun _ h => Header.retained _ _ h,?_⟩
  have ne : Header.setOsAbi src abi ≠ src := fun eq => different (eq ▸ set)
  have action : change src (fileCommand (some file) false none false {} false keep (some name)) =
      pure (Header.setOsAbi src abi) := by
    cases keep <;> simp [change,fileCommand,head,parsedName,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
  rw [singleCommand _ (by cases keep <;> rfl) file false false none {} keep (some name) none (parsed keep file name plain literal)]
  simp [fileErrors,fileAction,catchIO,bindIO,readFileMode_quiet quiet read,action,pureIO,ne,bne]
  simp only [← bind_pure_comp,bindIO]
  cases writeOutput file (Header.setOsAbi src abi) wr <;> fileResult
end OSAbi
