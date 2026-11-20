import NativeSetDash
import NativeSetFile
import ForeignIngress
namespace Patchelf.Research.NativeSetIngress
open Elf CLI OutputAction NativeSetFile
private theorem left {α β : Type} (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
def argv (word dest : String) := ["--set-rpath",word,"--output",dest,"input.elf"]
theorem parsed (word dest : String) (process : Bool) (literal : dest.startsWith "@" = false) :
    parseFlagArgs (argv word dest) {} process = (do
      let raw ← resolvePathValue word 2 process
      return .files (request raw dest)) := by
  simp [argv,request,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literal,
    FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]
def action (_raw src out : ByteArray) (dest : String) : IO Unit := do
  Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
  output dest out
  warning src out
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

theorem main_output_at (word dest : String) (raw src out : ByteArray)
    (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok raw entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : NeededPublic.Reached src entered)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (parsedSource : (parse src).isOk = true)
    (valid : (validateBytes out).isOk = true)
    (cache : (ClassView.view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true)
    (changed : ClassView.setClassPath src raw false none 4096 false = .ok out)
    (notX86 : (src[18]? == some 62) = false)
    (notMips : ClassView.linuxMips32 src = false)
    (relocations : ClassView.retainRuntimeRelocations src out = .ok ()) :
    main (argv word dest) initial =
      NeededPublic.commandAction (action raw src out dest) entered := by
  let a := request raw dest
  have dash : "--set-rpath".startsWith "-" = true := literal_dash
  have selected : main (argv word dest) = runFlags (argv word dest) true := by
    simp only [argv,main,dash,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  have parsedAt : parseFlagArgs (argv word dest) {} true initial = .ok (.files a) entered := by
    rw [parsed _ _ _ literal]
    change EST.bind _ _ _ = _
    simp only [EST.bind,resolved]
    rfl
  rw [selected,run_parsed_at _ a dest initial entered rfl parsedAt rfl named]
  unfold parsedCommand NeededPublic.commandAction
  simp only [show a.has "--debug" = false from rfl,show a.has "--force-rpath" = false from rfl,
    show a.value "--page-size" = none from rfl,Option.bind_none,Bool.false_or,
    show a.files = #["input.elf"] from rfl,← Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  apply sameThen
  apply sameCatch
  apply afterIO
  intro setting w₁ env
  apply afterIO
  intro _ w₂ enabled
  apply sameThen
  apply sameThen
  apply afterIO
  intro _ w₃ logged
  apply sameThen
  cases read : IO.FS.readBinFile "input.elf" w₃ with
  | error e w₄ =>
    unfold flagFile NeededPublic.readAction
    change EST.bind (IO.FS.readBinFile _) _ w₃ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]
  | ok bytes w₄ =>
    have same := reached setting w₁ w₂ w₃ bytes w₄ env enabled logged read
    subst bytes
    change flagFile a (options dest setting.isSome) "input.elf" w₃ = _
    rw [NativeSetFile.reached raw dest "input.elf" src out _ _ read native parsedSource valid cache changed setting.isSome]
    rw [NativeSetFile.publication raw dest "input.elf" src out native notX86 notMips relocations setting.isSome]
    unfold NeededPublic.readAction action
    change _ = EST.bind (IO.FS.readBinFile _) _ w₃
    simp only [EST.bind,read]

#print axioms main_output_at
end Patchelf.Research.NativeSetIngress
