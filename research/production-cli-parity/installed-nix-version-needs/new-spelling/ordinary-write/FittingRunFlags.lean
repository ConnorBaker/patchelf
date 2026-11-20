import FittingPublish
open Patchelf.Elf Patchelf.CLI
namespace Patchelf.Research.FittingCommand

private abbrev singleOptions (dest : String) (debug : Bool) : Options :=
  {outputPath := some ⟨dest⟩, debug}

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

private theorem assocIO (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

/-- The actual handler splits at its first read; the rest receives those bytes. -/
private theorem splitFile (text : ByteArray) (dest file : String) :
    ∃ next : Bool → ByteArray → IO Unit, ∀ debug,
      flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug) := by
  have split (debug : Bool) : ∃ k : ByteArray → IO Unit,
      flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= k) := by
    unfold flagFile
    exact ⟨_,rfl⟩
  exact ⟨fun d => (split d).choose,fun d => (split d).choose_spec⟩

def runOne (file : String) (after : Bool → ByteArray → IO Unit) : IO UInt32 := do
  try
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    Patchelf.Log.debug s!"processing {file}"
    after debug (← IO.FS.readBinFile ⟨file⟩)
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

theorem run_single (argv : List String) (process : Bool) (text src : ByteArray)
    (dest file : String) (action : Bool → IO Unit)
    (nonempty : argv.isEmpty = false) (named : dest ≠ "")
    (parsed : parseFlagArgs argv {} process = pure (.files (args text dest #[file])))
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ w = action debug w') :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags argv process = runOne file (fun debug bytes =>
        if bytes = src then action debug else next debug bytes) := by
  obtain ⟨next,body⟩ := splitFile text dest file
  refine ⟨next,body,?_⟩
  have fileEq (debug : Bool) :
      flagFile (args text dest #[file]) (singleOptions dest debug) ⟨file⟩ =
        (do let bytes ← IO.FS.readBinFile ⟨file⟩; if bytes = src then action debug else next debug bytes) := by
    funext w
    cases read : IO.FS.readBinFile ⟨file⟩ w with
    | error e w' =>
      rw [body]
      change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = EST.bind (IO.FS.readBinFile ⟨file⟩) _ w
      simp [EST.bind,read]
    | ok bytes w' =>
      by_cases same : bytes = src
      · subst bytes
        rw [phase debug w w' read]
        change _ = EST.bind (IO.FS.readBinFile ⟨file⟩) _ w
        simp [EST.bind,read]
      · rw [body]
        change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = EST.bind (IO.FS.readBinFile ⟨file⟩) _ w
        simp [EST.bind,read,same]
  unfold runFlags runOne
  simp only [args,singleOptions] at fileEq
  simp [nonempty,parsed,leftIO,args,FlagArgs.has,FlagArgs.value,List.lookup,
    Option.filter_some,named,fileEq,assocIO]

end Patchelf.Research.FittingCommand
#print axioms Patchelf.Research.FittingCommand.run_single
