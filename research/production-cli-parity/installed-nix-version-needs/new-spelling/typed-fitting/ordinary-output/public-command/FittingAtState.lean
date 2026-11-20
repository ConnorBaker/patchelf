import FittingOuter
import FittingResume
import FittingActionSource
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Research.FittingOuter
open FittingSlot FreshPath

def request (text : ByteArray) (dest : String) (files : Array String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-rpath",.inr text)],files}

def atState (opts : Options) (dest : String) (files : Array String) (src text : ByteArray)
    (pe : ParsedElf) (a : Accepted src text pe.elf opts.forceRpath) (next : ParsedElf)
    (parsed : parse src = .ok pe) (ident : next.elf = a.proposed) (reopen : parse (emit src a.words) = .ok next)
    (step : Resumed opts src text (emit src a.words) pe next) :
    Except String (PLift (ordinaryPathOutput (request text dest files) opts src true = pure (emit src a.words))) := do
  let ⟨outer⟩ ← source src pe a.proposed
  let changed ← changedAction src text pe
  let folded := (changed.actions opts dest files).trans step
  return ⟨ordinary_source (request text dest files) opts src pe next a.proposed outer parsed
    rfl rfl _ folded rfl reopen ident⟩

end Patchelf.Research.FittingOuter
#print axioms Patchelf.Research.FittingOuter.atState
