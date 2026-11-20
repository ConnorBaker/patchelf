import RemoveCommand
import ReachedWP
open Std.Do Patchelf.CLI Patchelf.Research.ReachedWP
open scoped Patchelf.Research.ReachedWP
#synth WPMonad FlagRun _

theorem failed_before_publication (read : IO α) (k : α → IO β) (w s : World) (e : IO.Error)
    (h : read w = .error e s) : (wp (read >>= k)).apply (exactResult (.error e s)) w |>.down := by
  rw [WPMonad.wp_bind,PredTrans.apply_Bind_bind]
  change (match read w with | .ok b s' => (wp (k b)).apply _ s' | .error e' s' => (exactResult _).2.1 e' s').down
  rw [h]; rfl
#print axioms failed_before_publication

open Patchelf.Research.GeneralRemoval
theorem read_error (dest : String) (path : System.FilePath) (w s : World) (e : IO.Error)
    (h : IO.FS.readBinFile path w = .error e s) :
    flagFile (request dest) (opts dest) path w = .error e s := by
  apply (exact_iff _ _ _).mp
  unfold flagFile
  exact failed_before_publication _ _ _ _ _ h

private def chmod (dest : String) := IO.Process.output {cmd := "chmod",args := #["+x","--",dest]}

private theorem after_write (dest : String) (bytes : ByteArray) (w₀ w₁ w₂ : World)
    (missing : (System.FilePath.mk dest).pathExists w₀ = ⟨false,w₁⟩)
    (written : IO.FS.writeBinFile ⟨dest⟩ bytes w₁ = .ok () w₂)
    (unix : System.Platform.isWindows = false) :
    output dest bytes w₀ = (do let p ← chmod dest
                               if p.exitCode != 0 then throw (IO.userError p.stderr) : IO Unit) w₂ := by
  have h : (liftM ((System.FilePath.mk dest).pathExists) : IO Bool) w₀ = .ok false w₁ := by
    change (match (System.FilePath.mk dest).pathExists w₀ with | ⟨b,s⟩ => EST.Out.ok b s) = _
    rw [missing]
  apply (exact_iff _ _ _).mp
  unfold output
  apply (bind_at _ _ h _).mpr
  apply (exact_iff _ _ _).mp
  apply (bind_at _ _ written _).mpr
  simp only [unix,Bool.not_false,Bool.true_and,↓reduceIte]; rfl

theorem chmod_error_after_write (h : (System.FilePath.mk dest).pathExists w₀ = ⟨false,w₁⟩)
    (write : IO.FS.writeBinFile ⟨dest⟩ bytes w₁ = .ok () w₂) (unix : System.Platform.isWindows = false)
    (failed : chmod dest w₂ = .error e w₃) : output dest bytes w₀ = .error e w₃ := by
  rw [after_write _ _ _ _ _ h write unix]
  apply (exact_iff _ _ _).mp
  exact failed_before_publication _ _ _ _ _ failed

theorem chmod_nonzero_after_write (h : (System.FilePath.mk dest).pathExists w₀ = ⟨false,w₁⟩)
    (write : IO.FS.writeBinFile ⟨dest⟩ bytes w₁ = .ok () w₂) (unix : System.Platform.isWindows = false)
    (finished : chmod dest w₂ = .ok p w₃) (bad : p.exitCode != 0) :
    output dest bytes w₀ = .error (IO.userError p.stderr) w₃ := by
  rw [after_write _ _ _ _ _ h write unix]
  apply (exact_iff _ _ _).mp
  apply (bind_at _ _ finished _).mpr
  simp only [bad,↓reduceIte]; rfl
#print axioms read_error
#print axioms chmod_error_after_write
#print axioms chmod_nonzero_after_write
