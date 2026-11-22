import MainEntry
open Patchelf Elf CLI
namespace BareRunpath

/-- After successful ingress, the file theorem can use the default non-debug options at
the state following the three real setup effects. The command retains its error handler. -/
theorem enabledFile (word dest : String) (raw : ByteArray) (action : IO Unit)
    (wi wp w₁ w₂ w₃ reached : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true wi = .ok raw wp)
    (literal : dest.startsWith "@"=false) (named : dest≠"")
    (env : IO.getEnv "PATCHELF_DEBUG" wp = ⟨none,w₁⟩)
    (enable : Log.setEnabled false w₁ = .ok () w₂)
    (log : Log.debug "processing input.elf" w₂ = .ok () w₃)
    (issued : flagFile (args raw dest "input.elf") {outputPath:=some ⟨dest⟩} "input.elf" w₃ = action reached) :
    main (argv word dest) wi = (do
      try
        action
        return (0 : UInt32)
      catch e =>
        IO.eprintln s!"patchelf: {e}"
        return (1 : UInt32) : IO UInt32) reached := by
  rw [mainSelects,command _ _ _ _ _ resolved literal named]
  simp only [← Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  have bindAt {α β : Type} (x : IO α) (k : α → IO β) (w : Void IO.RealWorld) :
      (x >>= k) w = (match x w with | .ok y z => k y z | .error e z => .error e z) := by
    change EST.bind _ _ _ = _
    cases h : x w <;> simp only [EST.bind,h]
  have pureAt {α : Type} (x : α) (w : Void IO.RealWorld) : (pure x : IO α) w = .ok x w := rfl
  have got : (liftM (IO.getEnv "PATCHELF_DEBUG") : IO (Option String)) wp = .ok none w₁ := by
    change EST.Out.ok (IO.getEnv "PATCHELF_DEBUG" wp).1 (IO.getEnv "PATCHELF_DEBUG" wp).2 = _
    rw [env]
  have logged : Log.debug (toString "processing " ++ toString "input.elf") w₂ = .ok () w₃ := log
  unfold tryCatch
  change EST.bind (EST.tryCatch _ _) _ wp = EST.bind (EST.tryCatch _ _) _ reached
  cases result : action reached <;>
    simp only [EST.bind,EST.tryCatch,bindAt,pureAt,got,Option.isSome_none,enable,logged,issued,result] <;> rfl
end BareRunpath
