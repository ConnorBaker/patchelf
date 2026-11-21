import Joined
namespace Patchelf.CLI.DebugCapacityProof
open Elf Elf.ClassView
def argv := ["--add-debug-tag","--output","OUT","INPUT"]
private theorem left (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl

private theorem assoc (x : IO α) (f : α → IO β) (g : β → IO γ) :
    (x >>= f) >>= g = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

theorem ingress (proc : Bool) : parseFlagArgs argv {} proc = pure (.files args) := by
  simp +decide [argv,args,parseFlagArgs,parseFlagArgs.go,show "OUT".startsWith "@" = false from by decide +kernel,resolveValue,FlagArgs.value,FlagArgs.pathValue,FlagArgs.has,List.lookup,left]

def program (out : ByteArray) : IO UInt32 := do
  try
    let dbg := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled dbg
    Patchelf.Log.debug "processing INPUT"
    let _ ← IO.FS.readBinFile "INPUT"
    write out
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

theorem literal (p : Elf.ClassView.DebugCapacityProof.Source src)
    (source : ∀ w bytes w', IO.FS.readBinFile "INPUT" w = .ok bytes w' → bytes = src)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (mips : linuxMips32 src = true) (proc : Bool) :
    runFlags argv proc = program p.out := by
  have file (debug : Bool) : flagFile args (opts debug) "INPUT" =
      (do let _ ← IO.FS.readBinFile "INPUT"; write p.out) := by
    funext w
    cases h : IO.FS.readBinFile "INPUT" w with
    | error e w' =>
      unfold flagFile
      change EST.bind (IO.FS.readBinFile _) _ w = EST.bind (IO.FS.readBinFile _) _ w
      simp only [EST.bind,h]
    | ok bytes w' =>
      have eq := source w bytes w' h
      subst bytes
      rw [(p.publish debug w w' h foreign mips).1]
      change _ = EST.bind (IO.FS.readBinFile _) _ w
      simp only [EST.bind,h]
  unfold runFlags program
  rw [if_neg (by decide : ¬ argv.isEmpty = true)]
  simp only [ingress,left]
  simp only [show args.has "--debug" = false from rfl,Bool.false_or,show args.value "--page-size" = none from rfl,
    Option.bind_none,show args.value "--output" = some "OUT" from rfl,show args.has "--force-rpath" = false from rfl,
    show args.files = #["INPUT"] from rfl,← Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  change _ = _
  simp only [show Option.map System.FilePath.mk ((some "OUT").filter (· != "")) = some "OUT" from rfl]
  unfold opts at file
  simp only [Option.bind_eq_bind,Option.bind,Option.pure_def,file,assoc,left]
  rfl
#print axioms literal
end Patchelf.CLI.DebugCapacityProof
