import MipsPublication
import Patchelf.Main
namespace MipsRemoval
open Patchelf Patchelf.CLI
def argv := ["--remove-needed","libfoo.so","--output","OUT","INPUT"]
def file (out : ByteArray) : IO Unit := do
  let _ ← IO.FS.readBinFile "INPUT"
  write out
def command (out : ByteArray) : IO UInt32 := do
  try
    let dbg := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled dbg
    for path in #["INPUT"] do
      Patchelf.Log.debug s!"processing {path}"
      file out
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return (1 : UInt32)

def Reached (src : ByteArray) (w : Void IO.RealWorld) : Prop :=
  ∀ setting w₁ w₂ w₃ bytes w₄,
    (liftM (IO.getEnv "PATCHELF_DEBUG") : IO (Option String)) w = .ok setting w₁ →
    Patchelf.Log.setEnabled setting.isSome w₁ = .ok () w₂ →
    Patchelf.Log.debug "processing INPUT" w₂ = .ok () w₃ →
    IO.FS.readBinFile "INPUT" w₃ = .ok bytes w₄ → bytes = src

private theorem afterIO (x : IO α) (f g : α → IO β) (w : Void IO.RealWorld)
    (eq : ∀ v w', x w = .ok v w' → f v w' = g v w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  cases h : x w with
  | ok v w' => simpa only [EST.bind,h] using eq v w' h
  | error e w' => simp only [EST.bind,h]

private theorem sameThen {x y : IO α} (k : α → IO β) (w : Void IO.RealWorld)
    (eq : x w = y w) : (x >>= k) w = (y >>= k) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  simp only [EST.bind,eq]

private theorem sameCatch {x y : IO α} (k : IO.Error → IO α) (w : Void IO.RealWorld)
    (eq : x w = y w) : (tryCatch x k) w = (tryCatch y k) w := by
  change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
  simp only [EST.tryCatch,eq]

def Spelling := "libfoo.so".startsWith "@" = false ∧ "OUT".startsWith "@" = false ∧
  "libfoo.so".contains '�' = false ∧ "--remove-needed".startsWith "-" = true
instance : Decidable Spelling := by unfold Spelling; infer_instance
def spelling : Except String (PLift Spelling) :=
  if h : Spelling then .ok ⟨h⟩ else .error "expected literal remove-needed request"
theorem normal (sp : Spelling) (src out : ByteArray) (initial : Void IO.RealWorld) (reach : Reached src initial)
    (publication : ∀ dbg w w', IO.FS.readBinFile "INPUT" w = .ok src w' →
      flagFile args (opts dbg) "INPUT" w = write out w') : main argv initial = command out initial := by
  have parse : parseFlagArgs argv {} true = pure (.files args) := by
    have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
    simp [parseFlagArgs,argv,parseFlagArgs.go,switches,operands,resolveValue,resolvePathValue,
      operandBytes,sp.1,
      sp.2.1,sp.2.2.1,
      FlagArgs.value,FlagArgs.has,FlagArgs.pathValue,List.lookup,left,args]
  have dispatch : main argv = runFlags argv true := by
    simp only [argv,main,sp.2.2.2,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  rw [dispatch]
  have left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
  simp only [runFlags,show argv.isEmpty = false from rfl,Bool.false_eq_true,↓reduceIte,
    parse,left,show args.has "--debug" = false from rfl,Bool.false_or,show args.files = #["INPUT"] from rfl,
    command,←Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  simp only [show args.value "--page-size" = none from rfl,show args.value "--output" = some "OUT" from rfl,
    show args.has "--force-rpath" = false from rfl,Option.bind_none]
  have outName : Option.map System.FilePath.mk (Option.filter (fun x => x != "") (some "OUT")) = some ⟨"OUT"⟩ := rfl
  simp only [outName]
  apply sameThen
  apply sameCatch
  apply afterIO
  intro setting w₁ environment
  apply afterIO
  intro _ w₂ enabled
  apply sameThen
  apply sameThen
  apply afterIO
  intro _ w₃ logged
  apply sameThen
  change flagFile args (opts setting.isSome) "INPUT" w₃ = file out w₃
  cases got : IO.FS.readBinFile "INPUT" w₃ with
  | error e w' =>
    have stop (k : ByteArray → IO Unit) : (IO.FS.readBinFile "INPUT" >>= k) w₃ = .error e w' := by
      change EST.bind _ _ _ = _
      simp [EST.bind,got]
    unfold flagFile file
    rw [stop,stop]
  | ok bytes w' =>
    obtain rfl := reach setting w₁ w₂ w₃ bytes w' environment enabled logged got
    rw [publication setting.isSome w₃ w' got]
    unfold file
    change _ = EST.bind _ _ _
    simp only [EST.bind,got]
end MipsRemoval

#print axioms MipsRemoval.normal
