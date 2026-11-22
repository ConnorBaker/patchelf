import Restoration
import FramedGrowth
import PreferredValid
open Patchelf Elf ClassView FileTrailer CLI Moved.Publication PackageRpath.Publication WinningValidity
namespace Restored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Single (src : ByteArray) (e : ElfFile) : Prop :=
  ∃ r, (split src e).holes.filter (hasData src)=#[r] ∧ 64≤r.start ∧ r.start≤r.stop ∧ r.stop≤src.size

theorem stored (a : FlagArgs) (o : Options) (abi : a.value "--set-os-abi"=none)
    (original : pathNameSource src=.ok (some s)) (single : Single src e)
    (choice : storedMode? src ((a.pathValue "--set-rpath").getD {}) e o.forceRpath=some body) :
    Ensures (restorePathOutput a o src e (split src e) body) (ValidOrSame src) := by
  by_cases identity : body=src
  · subst body
    simpa [restorePathOutput] using pureP (a:=src) (P:=ValidOrSame src) (.inl rfl)
  have ⟨whole,validBool,_⟩ := (StoredPolicy.equations original choice).1.resolve_left identity
  cases valid : validateBytes body with
  | error why => rw [valid] at validBool; cases validBool
  | ok u =>
    cases u
    cases raw : parse body with
    | error why => simp [validateBytes,raw] at valid
    | ok pe =>
      obtain ⟨r,one,safe,order,limit⟩ := single
      unfold restorePathOutput
      simp only [beq_iff_eq,identity,if_false]
      cases success : restore src e (split src e) body with
      | error msg => intro w t y why; cases why
      | ok out =>
        have v := restored whole identity raw valid one safe order limit success
        have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
        simp only [IO.ofExcept,left]
        split
        · split
          · simp only [abi]
            exact pureP (.inr (RestoreGrow.framed_getD valid v))
          · exact pureP (.inr v)
        · exact pureP (.inr v)
theorem preferredOne (input : ordinaryPathInput a src=pure pe)
    (mode : a.has "--no-clobber-old-sections"=false) (keep : a.has "--remove-rpath"=false)
    (abi : a.value "--set-os-abi"=none) (original : pathNameSource src=.ok (some s)) (single : Single src pe.elf) :
    Ensures (preferredPathOutput a cfg src) (ValidOrSame src) := by
  cases choice : storedMode? src ((a.pathValue "--set-rpath").getD {}) pe.elf cfg.forceRpath with
  | none => exact notStored input mode keep original choice
  | some body =>
    have left {α β : Type} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
    simp only [preferredPathOutput,input,left,mode,Bool.not_false,if_true,choice]
    change Ensures ((restorePathOutput a cfg src pe.elf (split src pe.elf) body) >>= pure) _
    exact bindEnsures (stored a cfg abi original single choice) (fun _ ok => pureP ok)
end Restored
