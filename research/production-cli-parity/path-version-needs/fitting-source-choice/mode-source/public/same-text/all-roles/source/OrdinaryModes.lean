import MixedCommand
open Patchelf Patchelf.Elf Patchelf.CLI
namespace OriginalComparison.ForceCLI

inductive Publication where | fitted | identity | registered deriving Repr

def Publication.perform (k : Publication) (src out : ByteArray) (dest : String) : IO Unit :=
  match k with
  | .fitted => do output ⟨dest⟩ out; warning src out
  | .identity => output ⟨dest⟩ out
  | .registered => do Log.debug "using class-indexed DYNAMIC path realization"; output ⟨dest⟩ out; warning src out

def Writes (k : Publication) (text dest file : String) (src out : ByteArray) : Prop :=
  ∃ next : Bool → ByteArray → IO Unit,
    (∀ debug, flagFile (args text.toUTF8 dest #[file]) (singleOptions dest debug) ⟨file⟩ =
      (IO.FS.readBinFile ⟨file⟩ >>= next debug)) ∧
    runFlags ["--force-rpath","--set-rpath",text,"--output",dest,file] true = runOne file (fun dbg bytes =>
      if bytes = src then k.perform src out dest else next dbg bytes)

def ordinaryModes (src : ByteArray) (text dest file : String) :
    Except String {r : Publication × ByteArray // Writes r.1 text dest file src r.2} := do
  match originalCommand src text dest file with
  | .ok ⟨f,⟨pub⟩⟩ => return ⟨(.fitted,StoredNeeded.emit src f.plan.words),pub⟩
  | .error why =>
    if let .ok ⟨fixed⟩ := identityCommand src text dest file then
      return ⟨(.identity,src),fixed⟩
    match mixedCommand src text dest file with
    | .ok ⟨out,claim⟩ => return ⟨(.registered,out),claim.1⟩
    | .error _ => throw why

theorem fits_first (admitted : originalCommand src text dest file = .ok ⟨f,pub⟩) :
    (ordinaryModes src text dest file).map Subtype.val = .ok (.fitted,StoredNeeded.emit src f.plan.words) := by
  simp [ordinaryModes,admitted,pure,Except.pure]
  rfl

end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.ordinaryModes
#print axioms OriginalComparison.ForceCLI.fits_first
