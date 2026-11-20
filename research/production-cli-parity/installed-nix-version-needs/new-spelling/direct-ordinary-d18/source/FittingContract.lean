import FittingPublish
import PublicationFacts
import VersionEffects
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingCommand
open MappedPathSet VersionSupport

def options (dest : String) (dbg : Bool) : Options := {outputPath := some ⟨dest⟩, debug := dbg}

def Public (src text out : ByteArray) (file dest : String) (dbg : Bool) : Prop :=
  ∃ s t, pathNameSource src = .ok (some s) ∧ pathNameSource out = .ok (some t) ∧
    src ≠ out ∧ normalize t.meaning = setMeaning s.meaning text false ∧ policies t = policies s ∧
    VersionReads src out s ∧ validateBytes out = .ok () ∧ retainRuntimeRelocations src out = .ok () ∧
    (∃ a b, initialObjectsAt src s = .ok a ∧ initialObjectsAt out t = .ok b ∧ (a == b) = true) ∧
    (∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧ (a == b) = true) ∧
    MappedPathSet.check src s text false out = .ok out ∧
    ordinaryPathOutput (args text dest #[file]) (options dest dbg) src true = pure out ∧
    ∀ w₀ w₁ : Void IO.RealWorld, IO.FS.readBinFile ⟨file⟩ w₀ = .ok src w₁ →
      flagFile (args text dest #[file]) (options dest dbg) ⟨file⟩ w₀ =
        (do output ⟨dest⟩ out; warning src out) w₁

end Patchelf.Research.FittingCommand
