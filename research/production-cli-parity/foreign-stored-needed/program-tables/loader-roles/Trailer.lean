import Patchelf.Elf.FileTrailer
open Patchelf.Elf
namespace TrailerReadSupport

theorem body_for_observed_end (src : ByteArray) (elf : ElfFile) (stop : Nat)
    (trailer : (FileTrailer.ownership src elf).stop < src.size)
    (observed : ClassView.noteReadEnd src = .ok stop) :
    (FileTrailer.split src elf).body =
      src.extract 0 (max (FileTrailer.ownership src elf).stop stop) := by
  simp only [FileTrailer.split,observed,Nat.not_le_of_lt trailer,Except.toOption,Id.run,
    ↓reduceIte,Option.getD_some,Bind.bind]
  split <;> split <;> rfl

#print axioms body_for_observed_end
end TrailerReadSupport
