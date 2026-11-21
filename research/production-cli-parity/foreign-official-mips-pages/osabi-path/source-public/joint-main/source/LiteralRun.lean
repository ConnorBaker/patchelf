import FileIngress
open Patchelf Patchelf.Elf Patchelf.CLI
namespace ModeCommand.Literal
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

private theorem assocIO (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

/-- The actual handler splits at its first read; the rest receives those bytes. -/
private theorem splitFile (a : FlagArgs) (dest file : String) (force : Bool) :
    ∃ next : Bool → ByteArray → IO Unit, ∀ debug,
      flagFile a (opts dest force debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug) := by
  have split (debug : Bool) : ∃ k : ByteArray → IO Unit,
      flagFile a (opts dest force debug) ⟨file⟩ =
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

theorem run_one_args (a : FlagArgs) (argv : List String) (process : Bool) (src : ByteArray)
    (dest file : String) (action : Bool → IO Unit) (force : Bool)
    (nonempty : argv.isEmpty = false) (named : dest ≠ "")
    (files : a.files = #[file]) (dbg : a.has "--debug" = false)
    (page : a.value "--page-size" = none) (output : a.value "--output" = some dest)
    (mode : a.has "--force-rpath" = force)
    (parsed : parseFlagArgs argv {} process = pure (.files a))
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile a (opts dest force debug) ⟨file⟩ w = action debug w') :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile a (opts dest force debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags argv process = runOne file (fun debug bytes =>
        if bytes = src then action debug else next debug bytes) := by
  obtain ⟨next,body⟩ := splitFile a dest file force
  refine ⟨next,body,?_⟩
  have fileEq (debug : Bool) :
      flagFile a (opts dest force debug) ⟨file⟩ =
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
  simp only [opts,options] at fileEq
  simp [nonempty,parsed,leftIO,files,dbg,page,output,mode,Option.filter_some,named,fileEq,assocIO]

theorem run_single (argv : List String) (process : Bool) (text src : ByteArray)
    (dest file : String) (action : Bool → IO Unit) (force : Bool)
    (nonempty : argv.isEmpty = false) (named : dest ≠ "")
    (parsed : parseFlagArgs argv {} process = pure (.files (args text dest file force)))
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ w = action debug w') :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text dest file force) (opts dest force debug) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags argv process = runOne file (fun debug bytes =>
        if bytes = src then action debug else next debug bytes) := by
  apply run_one_args _ argv process src dest file action force nonempty named <;>
    first | exact parsed | exact phase | cases force <;> rfl

end ModeCommand.Literal
