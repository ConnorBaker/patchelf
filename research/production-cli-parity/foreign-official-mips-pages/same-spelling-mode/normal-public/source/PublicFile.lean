import PublicSource
import ModePublication
import PublicationSpec
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand

/-- Exact operating-system action after the original read. No success of write,
chmod, logging or stderr is assumed. -/
def fileAction (dest : String) (src out : ByteArray) : IO Unit := do
 Log.debug "using class-indexed DYNAMIC path realization"
 output dest out
 warning src out

theorem source_file (c : PublicSource src text force) (dest : String)
 (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
 (read : IO.FS.readBinFile path w₀=.ok src w₁) :
 flagFile (request text dest force) (options dest force) path w₀ =
 fileAction dest src (emit src c.pure.source.ws) w₁ := by
 rw [flag_reached text dest force path src _ w₀ w₁ read c.pure.class_ c.pure.actual]
 have phase := path_or_needed src (emit src c.pure.source.ws) text dest force path c.cache c.pure.retained.2.2
 have pub := path_output src (emit src c.pure.source.ws) text dest force path
  c.pure.class_ c.machine c.pure.mips c.published c.noOS c.noOS' c.names c.roleCheck
 rw [phase,pub]
 rfl

/-- The public result retains only emitted bytes at runtime. Applicability
witnesses and every source/target observation are erased proofs. -/
def FileSpec (src text : ByteArray) (force : Bool) (out : ByteArray) : Prop :=
 setClassPath src text force none 4096 false=.ok out ∧
 Observations src out text (if force then 15 else 29) ∧
 ModeVersions.Retained src out ∧
 ∀ dest path w₀ w₁, IO.FS.readBinFile path w₀=.ok src w₁ →
  flagFile (request text dest force) (options dest force) path w₀=fileAction dest src out w₁

def verifiedFile (src text : ByteArray) (force : Bool) :
 Except String {out // FileSpec src text force out} := do
 let c ← publicSource src text force
 return ⟨emit src c.pure.source.ws,c.pure.actual,
  publication_observations c.published,c.pure.retained,source_file c⟩
end ModeCommand
#print axioms ModeCommand.verifiedFile
