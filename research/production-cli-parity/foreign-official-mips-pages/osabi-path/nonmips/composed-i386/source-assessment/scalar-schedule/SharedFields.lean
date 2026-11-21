module
public import Patchelf.Elf.ClassView
@[expose] public section
namespace Patchelf.Elf.ClassView
def stringFields (tab sizeRow path addr size tag index : Nat) : List (Nat × Slot × Nat) :=
  [(tab,.value,addr),(sizeRow,.value,size),(path,.tag,tag),(path,.value,index)]

@[inline] def applyStringFields (f : Format) (out : ByteArray) (fields : List (Nat × Slot × Nat)) :=
  fields.foldlM (init := out) fun b (base,slot,n) => f.put b f.dynamic base slot n

end Patchelf.Elf.ClassView
