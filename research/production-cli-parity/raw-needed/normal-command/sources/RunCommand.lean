import CommandSource
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

/-- The actual parser remains the authority for raw argv and counted-file operands. -/
def parsedCommand (adding : Bool) (spelling dest : String) (process : Bool) : IO UInt32 := do
  try
    let text ← resolvePathValue spelling 2 process
    let a := request adding text dest
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    let opts : Options := {debug,outputPath := ((some dest).filter (· != "")).map System.FilePath.mk}
    Patchelf.Log.debug "processing input.elf"
    flagFile a opts "input.elf"
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem io_assoc (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

 theorem run_parsed (adding : Bool) (spelling dest : String) (process : Bool)
    (literalDest : dest.startsWith "@" = false) :
    runFlags (arguments adding spelling dest) process = parsedCommand adding spelling dest process := by
  simp only [runFlags,show (arguments adding spelling dest).isEmpty = false from rfl,
    Bool.false_eq_true,if_false]
  rw [parse_operand adding spelling dest process literalDest]
  cases adding <;> simp [parsedCommand,
    request,operation,FlagArgs.has,FlagArgs.value,List.lookup,io_assoc,io_pure_bind,io_bind_pure,
    ←Array.forIn_toList,List.forIn_cons,List.forIn_nil] <;> rfl

/-- A real successful source read is the only filesystem input assumption. -/
def ReachedSource (src : ByteArray) (initial : Void IO.RealWorld) : Prop :=
  match (liftM (IO.getEnv "PATCHELF_DEBUG") : IO (Option String)) initial with
  | .error .. => True
  | .ok setting w =>
    match Patchelf.Log.setEnabled setting.isSome w with
    | .error .. => True
    | .ok () w =>
      match Patchelf.Log.debug "processing input.elf" w with
      | .error .. => True
      | .ok () w =>
        match IO.FS.readBinFile "input.elf" w with
        | .error .. => True
        | .ok bytes _ => bytes = src

def publicationCommand (adding : Bool) (spelling dest : String) (process : Bool)
    (src out : ByteArray) : IO UInt32 := do
  try
    let text ← resolvePathValue spelling 2 process
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    let opts : Options := {debug,outputPath := ((some dest).filter (· != "")).map System.FilePath.mk}
    Patchelf.Log.debug "processing input.elf"
    let _ ← IO.FS.readBinFile "input.elf"
    publishFlagFile (request adding text dest) opts "input.elf" src out
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

private theorem caught {x y : IO α} (k : IO.Error → IO α) (w : Void IO.RealWorld)
    (eq : x w = y w) : (tryCatch x k) w = (tryCatch y k) w := by
  change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
  simp only [EST.tryCatch,eq]
private theorem bound {x y : IO α} (k : α → IO β) (w : Void IO.RealWorld)
    (eq : x w = y w) : (x >>= k) w = (y >>= k) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  simp only [EST.bind,eq]
private theorem thenAt (x : IO α) (f g : α → IO β) (w : Void IO.RealWorld)
    (eq : ∀ v w', x w = .ok v w' → f v w' = g v w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  cases h : x w with
  | ok v w' => simpa only [EST.bind,h] using eq v w' h
  | error e w' => simp only [EST.bind,h]

theorem command_at (adding : Bool) (spelling dest : String) (process : Bool)
    (src out text : ByteArray) (initial afterOperand : Void IO.RealWorld)
    (literalDest : dest.startsWith "@" = false)
    (operand : resolvePathValue spelling 2 process initial = .ok text afterOperand)
    (reached : ReachedSource src afterOperand)
    (handler : ∀ opts w₀ w₁, IO.FS.readBinFile "input.elf" w₀ = .ok src w₁ →
      flagFile (request adding text dest) opts "input.elf" w₀ =
        publishFlagFile (request adding text dest) opts "input.elf" src out none w₁) :
    runFlags (arguments adding spelling dest) process initial =
      publicationCommand adding spelling dest process src out initial := by
  rw [run_parsed adding spelling dest process literalDest]
  unfold parsedCommand publicationCommand
  apply bound
  apply caught
  apply thenAt
  intro bytes w operand'
  rw [operand] at operand'
  cases operand'
  apply thenAt
  intro setting w₁ env
  apply thenAt
  intro _ w₂ enabled
  apply thenAt
  intro _ w₃ logged
  rw [← io_assoc]
  apply bound
  cases read : IO.FS.readBinFile "input.elf" w₃ with
  | error e w₄ =>
    unfold flagFile
    change EST.bind (IO.FS.readBinFile "input.elf") _ w₃ = EST.bind (IO.FS.readBinFile "input.elf") _ w₃
    simp only [EST.bind,read]
  | ok bytes w₄ =>
    have same : bytes = src := by
      simpa only [ReachedSource,env,enabled,logged,read] using reached
    subst bytes
    rw [handler _ w₃ w₄ read]
    change _ = EST.bind (IO.FS.readBinFile "input.elf") _ w₃
    simp only [EST.bind,read]

end Patchelf.Research.RawNeededCommand
