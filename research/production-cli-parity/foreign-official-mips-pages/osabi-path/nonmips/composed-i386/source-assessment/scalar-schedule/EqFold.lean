import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView
namespace ScheduleComparison
def prior (f : Format) (out : ByteArray) (tab sizeRow path addr size tag index : Nat) : Except String ByteArray := do
  let out ← f.put out f.dynamic tab .value addr
  let out ← f.put out f.dynamic sizeRow .value size
  let out ← f.put out f.dynamic path .tag tag
  f.put out f.dynamic path .value index
theorem exact (f : Format) (out : ByteArray) (tab sizeRow path addr size tag index : Nat) :
    (foldStringFields out (fun b => f.put b f.dynamic) tab sizeRow path addr size tag index) = prior f out tab sizeRow path addr size tag index := by
  unfold prior
  rfl
end ScheduleComparison
