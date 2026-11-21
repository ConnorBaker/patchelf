import LiteralRun
import PublicFile
open Patchelf Elf CLI
namespace ModeCommand.Literal

def Reached (entry : IO UInt32) (text dest file : String) (force : Bool) (src out : ByteArray) : Prop :=
 ∃ next : Bool → ByteArray → IO Unit,
   (∀ debug, flagFile (args text.toUTF8 dest file force) (opts dest force debug) ⟨file⟩ =
     (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
   entry = runOne file (fun debug bytes =>
    if bytes = src then fileAction dest src out else next debug bytes)

theorem fromFile (n : Names text dest file) (foreign : src[4]?=some 1)
    (spec : FileSpec src text.toUTF8 force out) :
    Reached (runFlags (argv text dest file force) true) text dest file force src out :=
 run_single _ true text.toUTF8 src dest file
   (fun _ => fileAction dest src out) force (by cases force <;> rfl) n.destName (parsed n force)
   (fun dbg w u h => (arguments_file src text.toUTF8 dest file force dbg w u h foreign spec.1).trans
     (spec.2.2.2 dest ⟨file⟩ w u h))

end ModeCommand.Literal
#print axioms ModeCommand.Literal.fromFile
