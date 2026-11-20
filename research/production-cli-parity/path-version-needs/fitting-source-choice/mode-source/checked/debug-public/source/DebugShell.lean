import DebugPublic
open Patchelf Patchelf.CLI OriginalComparison.ForceCLI DebugEquations
namespace DebugShell

def argv (text dest file : String) : List String :=
  ["--force-rpath","--set-rpath",text,"--output",dest,"--debug",file]

theorem parsed (lit : Literal text dest file) : parseFlagArgs (argv text dest file) {} true =
    pure (.files (explicitArgs text.toUTF8 dest #[file])) := by
  obtain ⟨raw,path,name,_,help,short,ver,rep,sw,op⟩ := lit
  change (do
    let bytes ← resolvePathValue text 3 true
    let value ← resolveValue dest
    parseFlagArgs.go true [file]
      {flags := ["--debug","--force-rpath"],values := [("--output",.inl value),("--set-rpath",.inr bytes)]} 7) = _
  simp only [resolvePathValue,operandBytes,resolveValue,path,raw,name,if_false,Bool.false_eq_true]
  change parseFlagArgs.go true [file] {flags := ["--debug","--force-rpath"],values := [("--output",.inl dest),("--set-rpath",.inr text.toUTF8)]} 7 = _
  rw [parseFlagArgs.go]
  · simp [sw,op,parseFlagArgs.go,explicitArgs,args,FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup]
    rfl
  all_goals first | assumption | simp

def envelope (file : String) (act : IO Unit) : IO UInt32 := do
  try
    let _ ← IO.getEnv "PATCHELF_DEBUG"
    Log.setEnabled true
    Log.debug s!"processing {file}"
    act
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

theorem dispatch (lit : Literal text dest file) :
    runFlags (argv text dest file) true = envelope file
      (flagFile (explicitArgs text.toUTF8 dest #[file]) (singleOptions dest true) ⟨file⟩) := by
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl
  have assoc {α β γ : Type} (x : IO α) (f : α → IO β) (g : β → IO γ) : ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x _ w
    cases h : x w <;> simp only [EST.bind,h] <;> rfl
  have parsed' := parsed lit
  have named := lit.2.2.2.1
  unfold runFlags envelope
  simp [show (argv text dest file).isEmpty = false from rfl,parsed',left,explicitArgs,args,singleOptions,
    FlagArgs.has,FlagArgs.value,List.lookup,Option.filter_some,named,assoc]
/-- The same parsed action sits inside the process envelope and publishes the elected bytes. -/
def qualify (src : ByteArray) (text dest file : String) :
    Except String ((f : FileSource src text.toUTF8 dest) × PLift
      (∃ act : IO Unit, runFlags (argv text dest file) true = envelope file act ∧
        ∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
          act w = (do output ⟨dest⟩ (Elf.StoredNeeded.emit src f.plan.words);
                       warning src (Elf.StoredNeeded.emit src f.plan.words)) w')) := do
  let ⟨f,⟨phase⟩⟩ ← debugCommand src text dest file
  let dec : Decidable (Literal text dest file) := by unfold Literal; infer_instance
  if lit : Literal text dest file then
    return ⟨f,⟨⟨_,dispatch lit,phase⟩⟩⟩
  throw "expected literal path, output and filename"
end DebugShell
#print axioms DebugShell.dispatch
#print axioms DebugShell.qualify
