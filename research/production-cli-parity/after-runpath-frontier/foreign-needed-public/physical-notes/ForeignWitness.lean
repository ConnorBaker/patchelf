import ForeignCommand

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

def ForeignEffect (src out x y : ByteArray) : Prop :=
  StoredNeeded.Effect src out [(x,y)] ∧
  (∃ frame, (noRuntimeCache src.size).run src = .ok ((),frame) ∧
    (noRuntimeCache out.size).run out = .ok ((),frame)) ∧
  ∀ textOld textNew dest iw mw ew,
    operandBytes textOld 2 true iw = .ok x mw → operandBytes textNew 3 true mw = .ok y ew →
    dest.startsWith "@" = false → dest ≠ "" → Reached src ew →
    main (argv textOld textNew dest) iw = command dest out ew

def foreignCertified (src old new : ByteArray) : Except String {out // ForeignEffect src out old new} := do
  if fmt : (src[4]? == some 1 || src[5]? == some 2) = true then
    let ⟨((),frame),absent⟩ ← marked ((noRuntimeCache src.size).run src)
    let ⟨r,generated⟩ ← marked (setFramed src [(old,new)] frame)
    return ⟨r.val,by
      obtain ⟨w,write,effect,target,command⟩ := foreign_public src old new frame fmt absent r.property.1.1
      have result : NeededReplacement.foreignStored src [(old,new)] = .ok r.val := by
        simp [NeededReplacement.foreignStored,absent,generated,Bind.bind,Except.bind,pure,Except.pure]
      rw [result] at write
      cases write
      exact ⟨effect,⟨frame,absent,target⟩,command⟩⟩
  else throw "expected ELF32 or big endian"
end Patchelf.Research.NeededPublic
