module
public import Patchelf.Elf.ClassView
@[expose] public section
namespace Patchelf.Elf.ClassView
@[inline] def foldStringFields (out : α) (assign : α → Nat → Slot → Nat → Except String α)
    (tab sizeRow path addr size tag index : Nat) : Except String α := do
  let out ← assign out tab .value addr
  let out ← assign out sizeRow .value size
  let out ← assign out path .tag tag
  assign out path .value index

end Patchelf.Elf.ClassView
