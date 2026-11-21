import Constructed
import HeaderStage
import PathlessRoute
open Patchelf Elf ClassView StoredNeeded CLI I386Image
namespace I386Construction
structure OriginalMeaning (input text : ByteArray) (force : Bool) (code : UInt8) (out : ByteArray) where
  before : View
  staged : ByteArray
  seen : view input=.ok before
  header : setClassOsAbi before input code=.ok staged
  elf32 : input[4]?=some 1
  little : input[5]?=some 1
  machine : (Format.mk false (input[5]?==some 2)).field input
    (Format.mk false (input[5]?==some 2)).header 0 .machine=3
  names : pathNameSource input=.ok none
  meaning : Meaning input staged before text (if force then 15 else 29) 4096 code out

/-- The public boundary erases original views, projected stage, acquisition
    witnesses and all interpretations. It retains only computed output bytes. -/
def qualified (input text : ByteArray) (force : Bool) (code : UInt8) :
    Except String {out // Nonempty (OriginalMeaning input text force code out)} := do
  let h ← header input code
  let out ← constructed input h.staged text h.original (if force then 15 else 29) 4096 code
  return ⟨out.val,by
    obtain ⟨meaning⟩ := out.property
    exact ⟨⟨h.original,h.staged,h.seen,h.stage,h.elf32,h.little,h.machine,
      PoolAppend.names_of_class h.seen h.elf32,meaning⟩⟩⟩
end I386Construction
#print axioms I386Construction.qualified
