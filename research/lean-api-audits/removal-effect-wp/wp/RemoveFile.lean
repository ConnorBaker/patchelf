import RemovalInput
import ReachedWP
open Std.Do Patchelf.Research.ReachedWP
open scoped Patchelf.Research.ReachedWP
namespace Patchelf.Research.GeneralRemoval
open Elf CLI

theorem file (dest : String) (path : System.FilePath) (src out : ByteArray)
    (pe : ParsedElf) (next : ProgramEditSource) (frame : Option ClassView.NoteFrame)
    (w₀ w₁ : Void IO.RealWorld) (opened : IO.FS.readBinFile path w₀ = .ok src w₁)
    (first : ClassView.StoredRunpath.removePreferred src = .error why)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (parsed : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : ¬(pe.elf.header.objType ≠ 2 ∧ pe.elf.header.objType ≠ 3))
    (performed : (flagRunActions (request dest) (opts dest)).run
      (start (FileTrailer.split src pe.elf).body pe) = pure ((),⟨next,none,frame⟩))
    (restored : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) next.bytes = .ok out)
    (notes : ∀ f, frame = some f → f.check out = .ok ())
    (valid : validateBytes out = .ok ()) :
    flagFile (request dest) (opts dest) path w₀ = (publishPathFile (request dest) (opts dest) path src out : IO Unit) w₁ := by
  apply (exact_iff _ _ _).mp
  unfold flagFile
  apply (bind_at _ _ opened _).mpr
  simp [request,opts,start] at performed
  simp [request,opts,FlagArgs.has,FlagArgs.bytesValue,classFlags,List.lookup,first,native,
    parsed,names,kind,IO.ofExcept,Except.mapError]
  apply (exact_iff _ _ _).mp
  apply (state_bind_at _ _ _ (congrFun performed w₁) _).mpr
  cases frame <;> simp [restored,valid,notes]
#print axioms file
end Patchelf.Research.GeneralRemoval
