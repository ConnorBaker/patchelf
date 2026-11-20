import ForcedArgs
import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OriginalComparison.ForceCLI

def args (text : ByteArray) (dest : String) (files : Array String) (force : Bool := true) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], values := [("--output",.inl dest),("--set-rpath",.inr text)],files}

def singleOptions (dest : String) (debug : Bool) (force : Bool := true) : Options :=
  {outputPath := some ⟨dest⟩, forceRpath := force, debug}

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

private theorem assocIO (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

/-- The actual handler splits at its first read; the rest receives those bytes. -/
private theorem splitFile (text : ByteArray) (dest file : String) (force : Bool) :
    ∃ next : Bool → ByteArray → IO Unit, ∀ debug,
      flagFile (args text dest #[file] force) (singleOptions dest debug force) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug) := by
  have split (debug : Bool) : ∃ k : ByteArray → IO Unit,
      flagFile (args text dest #[file] force) (singleOptions dest debug force) ⟨file⟩ =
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
    (dest file : String) (action : Bool → IO Unit) (force : Bool)
    (nonempty : argv.isEmpty = false) (named : dest ≠ "")
    (parsed : parseFlagArgs argv {} process = pure (.files (args text dest #[file] force)))
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text dest #[file] force) (singleOptions dest debug force) ⟨file⟩ w = action debug w') :
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ debug, flagFile (args text dest #[file] force) (singleOptions dest debug force) ⟨file⟩ =
        (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags argv process = runOne file (fun debug bytes =>
        if bytes = src then action debug else next debug bytes) := by
  obtain ⟨next,body⟩ := splitFile text dest file force
  refine ⟨next,body,?_⟩
  have fileEq (debug : Bool) :
      flagFile (args text dest #[file] force) (singleOptions dest debug force) ⟨file⟩ =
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
  cases force <;> simp only [Bool.false_eq_true, ↓reduceIte] at fileEq
  all_goals simp [nonempty,parsed,leftIO,args,FlagArgs.has,FlagArgs.value,List.lookup,
    Option.filter_some,named,fileEq,assocIO]

def output (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let newFile := !(← path.pathExists)
  IO.FS.writeBinFile path bytes
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd := "chmod",args := #["+x","--",path.toString]}
    if chmod.exitCode != 0 then throw (IO.userError chmod.stderr)

def warning (src out : ByteArray) : IO Unit := do
  if let some i := keptUnnamedSymbol? src out then
    IO.eprintln s!"warning: symbol table entry refers to an unnamed section (index {i}); section reference preserved"

theorem literal (text dest file : String) (src out : ByteArray) (force : Bool := true)
    (raw : text.contains '�' = false) (path : text.startsWith "@" = false)
    (name : dest.startsWith "@" = false) (named : dest ≠ "")
    (help : file ≠ "--help") (short : file ≠ "-h") (version : file ≠ "--version")
    (replace : file ≠ "--replace-needed") (sw : file ∉ switches) (op : file ∉ operands)
    (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld), IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest debug force) ⟨file⟩ w =
        (do output ⟨dest⟩ out; warning src out) w') :
    ∃ next : Bool → ByteArray → IO Unit, (∀ debug, flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest debug force) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
      runFlags (ForceArgs.argv text dest file force) true = runOne file (fun debug bytes =>
        if bytes = src then (do output ⟨dest⟩ out; warning src out) else next debug bytes) := by
  apply run_single _ _ _ _ _ _ _ force (by cases force <;> rfl) named _ phase
  exact ForceArgs.parsed text dest file raw path name help short version replace sw op force

end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.run_single
