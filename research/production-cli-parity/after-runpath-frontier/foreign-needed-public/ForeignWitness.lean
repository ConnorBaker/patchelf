import ForeignCommand
import NeededSourcePlan

namespace Patchelf.Research.NeededPublic
open Elf CLI StoredNeeded

def ForeignEffect (src out x y : ByteArray) : Prop :=
  StoredNeeded.Effect src out [(x,y)] ∧ ∀ textOld textNew dest iw mw ew,
    operandBytes textOld 2 true iw = .ok x mw → operandBytes textNew 3 true mw = .ok y ew →
    dest.startsWith "@" = false → dest ≠ "" → Reached src ew →
    main (argv textOld textNew dest) iw = command dest out ew

def foreignCertified (src old new : ByteArray) : Except String {out // ForeignEffect src out old new} := do
  let ⟨v,view⟩ ← marked (ClassView.view src)
  if fmt : (src[4]? == some 1 || src[5]? == some 2) = true then
    if absence : (v.section src ".note.nixos.ldcache").isOk = false then
      let p ← fromSource src [(old,new)]
      let out := emit src p.words
      return ⟨out,by
        obtain ⟨w,write,effect,command⟩ := foreign_public src old new v fmt view absence
          ⟨_,_,_,_,_,p.shape,p.assignments.property,p.licensed⟩
        obtain ⟨cert,success,data⟩ := p.emits
        have result : NeededReplacement.foreignStored src [(old,new)] = .ok out := by
          simp [NeededReplacement.foreignStored,view,absence,success, data,out,Bind.bind,Except.bind,pure,Except.pure]
        rw [result] at write
        cases write
        exact ⟨effect,command⟩⟩
    else throw "named Nix cache"
  else throw "expected ELF32 or big endian"

end Patchelf.Research.NeededPublic
