import SemanticPublish
open Patchelf Patchelf.Elf ClassView CLI StoredNeeded
namespace OriginalComparison.ForceCLI

/-- A source-read equation for each debug setting, including settings which
the process environment might never return. -/
def reachesEach (src : ByteArray) (text dest file : String) (force : Bool)
    (trace : Bool → Bool) (b : Bool → ByteArray) :=
  ∀ dbg w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
    flagFile (args text.toUTF8 dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ w =
      sendPath (trace dbg) src (b dbg) dest w'

structure Both (src : ByteArray) (text dest file : String) (force : Bool)
    (trace : Bool → Bool) (P : ByteArray → Prop) where
  bytes : Bool → ByteArray
  observes : ∀ d, P (bytes d)
  reached : reachesEach src text dest file force trace bytes

theorem Both.literal (p : Both src text dest file force trace P) (lit : Literal text dest file) :
    PublishesWhere text dest file src force trace P :=
  publishesWhereOfPhases lit trace p.bytes p.observes p.reached

def fileBoth {text : String} (f : FileSource src text.toUTF8 dest force) (file : String)
    (one : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.toUTF8.size ≤ f.plan.slot.stop) (frame : Frame src f.pe.elf f.plan.words) :
    Both src text dest file force (fun _ => false) (observedPath src f.roles text.toUTF8 force) :=
  ⟨fun _ => emit src f.plan.words,fun _ => check_to_observed f.check,by
    obtain ⟨restored,good,choice⟩ := frame
    exact fun dbg => phase f file dbg restored good choice one fits⟩
end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.fileBoth
