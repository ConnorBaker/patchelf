import ParsedAt
import NativePublic
namespace Patchelf.Research.ProductionInsertion
open Elf CLI OutputAction
theorem publish_bytes (src dst : ByteArray) (raw : ByteArray) (dest : String) (opts : Options) (path : System.FilePath)
    (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (source : (parse src).isOk = true)
    (target : (validateBytes dst).isOk = true)
    (candidate : ClassView.setClassPath src raw opts.forceRpath none (opts.pageSize.getD 4096) false = .ok dst) :
    flagFile (byteRequest raw dest) opts path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishFlagFile (byteRequest raw dest) opts path src dst) w₁ := by
  have bind_read (k : ByteArray → IO Unit) :
      (IO.FS.readBinFile path >>= k) w₀ = k src w₁ := by
    change EST.bind _ _ _ = _
    simp [EST.bind,read]
  unfold flagFile
  rw [bind_read]
  have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
  have right (act : IO Unit) : (act >>= fun x => pure x) = act := by
    funext w
    change EST.bind _ _ _ = _
    unfold EST.bind
    cases act w <;> rfl
  simp [byteRequest, FlagArgs.value, FlagArgs.pathValue, FlagArgs.has, List.lookup, candidate, source, target, left,right]

private theorem bound {x y : IO α} (k : α → IO β) (w : Void IO.RealWorld) (eq : x w = y w) :
    (x >>= k) w = (y >>= k) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  simp only [EST.bind,eq]

private theorem thenAt (x : IO α) (f g : α → IO β) (w : Void IO.RealWorld)
    (eq : ∀ v w', x w = .ok v w' → f v w' = g v w') : (x >>= f) w = (x >>= g) w := by
  change EST.bind _ _ _ = EST.bind _ _ _
  cases h : x w with
  | ok v w' => simpa only [EST.bind,h] using eq v w' h
  | error e w' => simp only [EST.bind,h]

private theorem caught {x y : IO α} (k : IO.Error → IO α) (w : Void IO.RealWorld)
    (eq : x w = y w) : (tryCatch x k) w = (tryCatch y k) w := by
  change EST.tryCatch _ _ _ = EST.tryCatch _ _ _
  simp only [EST.tryCatch,eq]

theorem raw_publication_at (s dest : String) (src raw out : ByteArray) (first initial : Void IO.RealWorld)
    (ambiguous : s.contains '�' = true) (arg : processOperand 2 s first = .ok raw initial)
    (lit : s.startsWith "@" = false) (litDest : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : ReachedSource src initial) (source : (parse src).isOk = true)
    (validation : validateBytes out = .ok ())
    (written : ClassView.setClassPath src raw false none 4096 false = .ok out) :
    main ["--set-rpath",s,"--output",dest,"input.elf"] first = literalCommand dest out initial := by
  let a := byteRequest raw dest
  rw [dispatch s dest,run_parsed_at _ a dest first initial rfl (parsed_raw_at s dest ambiguous lit litDest first initial raw arg) rfl named]
  unfold literalCommand
  simp only [show a.has "--debug" = false from rfl, show a.has "--force-rpath" = false from rfl,
    show a.value "--page-size" = none from rfl,Option.bind_none,Bool.false_or,
    show a.files = #["input.elf"] from rfl,←Array.forIn_toList,List.forIn_cons,List.forIn_nil]
  apply bound
  apply caught
  apply thenAt
  intro setting w₁ env
  apply thenAt
  intro _ w₂ enabled
  apply bound
  apply bound
  apply thenAt
  intro _ w₃ logged
  change Patchelf.Log.debug "processing input.elf" w₂ = _ at logged
  apply bound
  cases read : IO.FS.readBinFile "input.elf" w₃ with
  | error e w₄ =>
    unfold flagFile literalFile
    change EST.bind (IO.FS.readBinFile "input.elf") _ w₃ = EST.bind (IO.FS.readBinFile "input.elf") _ w₃
    simp only [EST.bind,read]
  | ok bytes w₄ =>
    have same : bytes = src := by
      simpa only [ReachedSource,env,enabled,logged,read] using reached
    subst bytes
    let opts : Options := {debug := setting.isSome,outputPath := some ⟨dest⟩}
    have p := publish_bytes src out raw dest opts "input.elf"
      w₃ w₄ read source (by rw [validation]; rfl) written
    rw [OutputAction.publish_explicit _ opts "input.elf" src out (dest := dest) rfl rfl] at p
    rw [p]
    unfold literalFile
    change _ = EST.bind (IO.FS.readBinFile "input.elf") _ w₃
    simp only [EST.bind,read]
end Patchelf.Research.ProductionInsertion
