import EmitSuffix
open Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView
def boundary (pos width : Nat) (bytes : ByteArray) :=
  let body := ByteArray.mk #[0x11,0x22]
  let tail := ByteArray.mk #[0xff,0,0x7f]
  let ws : Words := [(⟨pos,width⟩,bytes)]
  (decide (Licensed body ws []),
    (emit (body ++ tail) ws).data.toList,(emit body ws ++ tail).data.toList)
#guard boundary 1 1 ⟨#[0x33]⟩ == (true,[17,51,255,0,127],[17,51,255,0,127])
#guard boundary 2 0 {} == (true,[17,34,255,0,127],[17,34,255,0,127])
#guard boundary 1 2 ⟨#[0x33,0x44]⟩ == (false,[17,51,68,0,127],[17,51,255,0,127])
