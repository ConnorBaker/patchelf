import WindowPolicy
open Patchelf Elf ClassView CLI StoredNeeded

/-- Use with SourceWindow.observers va mask key. Any emitted offer is checked in that context. -/
def windowOrTemplate (va : Nat) (mask : UInt8) (key : ByteArray) : StoredAlternative := fun src text template spans =>
  if va < 31 then none else (windowChoice va mask key src text template spans).orElse fun _ => some none

theorem unchangedOffer (addr : 31 ≤ va) (found : windowChoice va mask key src raw tpl spans = some result) :
    windowOrTemplate va mask key src raw tpl spans = some result := by
  simp [windowOrTemplate,Nat.not_lt.mpr addr,found,Option.orElse]

theorem noSupplement (addr : 31 ≤ va) (missing : windowChoice va mask key src raw (emit src ws) spans = none) :
    storedOffer src raw ws frame spans (windowOrTemplate va mask key) = DynamicRows.write src ws frame := by
  simp [windowOrTemplate,Nat.not_lt.mpr addr,missing,Option.orElse,storedOffer]

theorem preserveWritten (addr : 31 ≤ va)
    (hit : storedOffer src raw ws frame spans (windowChoice va mask key) = .ok out) :
    storedOffer src raw ws frame spans (windowOrTemplate va mask key) = .ok out := by
  cases prior : windowChoice va mask key src raw (emit src ws) spans with
  | none => simp [storedOffer,prior,throw] at hit
  | some x =>
    have accepted := unchangedOffer addr prior
    simpa only [storedOffer,prior,accepted] using hit

theorem beforeFirstWindow (outside : va < 31) :
    windowOrTemplate va mask key src text tpl spans = none := by simp [windowOrTemplate,outside]

#print axioms unchangedOffer
#print axioms noSupplement
#print axioms preserveWritten
#print axioms beforeFirstWindow
