import NeededCommand
import NeededAdmissionWitness

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

def qualify (src old new : ByteArray) : Except String (Available src old new) := do
  let ⟨pe,file⟩ ← fileFacts src
  let plan ← fromSource src [(old,new)]
  if changed : (plan.owners.map (action [(old,new)]) == plan.owners) = false then
    let cache ← cachePolicy src pe.elf old new
    let ⟨header,checked⟩ ← NeededValidation.qualify src plan.words
    return ⟨pe,file,plan,changed,cache.down,header,checked⟩
  else throw "no elected dependency name changes"

def Effect (src dst x y : ByteArray) : Prop :=
  (∃ owners versions, interpret src = .ok (owners,versions) ∧
    interpret dst = .ok (owners.map (action [(x,y)]),versions)) ∧
  ∀ old new dest initial middle entered,
    operandBytes old 2 true initial = .ok x middle →
    operandBytes new 3 true middle = .ok y entered →
    dest.startsWith "@" = false → dest ≠ "" → Reached src entered →
    main (argv old new dest) initial = command dest dst entered

def certified (src x y : ByteArray) : Except String {out // Effect src out x y} := do
  let a ← qualify src x y
  let bytes := emit src a.plan.words
  return ⟨bytes,by
    obtain ⟨_,_,_,seen⟩ := a.plan.replacement a.parsed.elf a.file.runtime a.changed none
    exact ⟨⟨a.plan.owners,a.plan.versions,a.plan.seen,seen⟩,
      fun old new dest iw mw ew first second literal named reached =>
        (a.process old new dest iw mw ew first second literal named reached).1⟩⟩

end Patchelf.Research.NeededPublic
