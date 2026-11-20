import NeedWalk
import Patchelf.Elf.Serialize
namespace Patchelf.Research.NeedCanonical
open Elf
theorem writeArray_pack (enc : α → ByteArray) (xs : Array α) :
    writeArray enc xs = Decode.pack enc xs.toList := by
  unfold writeArray
  rw [← Array.foldl_toList]
  suffices h : ∀ (ys : List α) (acc : ByteArray),
      ys.foldl (fun out x => out ++ enc x) acc = acc ++ Decode.pack enc ys by
    simpa using h xs.toList ByteArray.empty
  intro ys
  induction ys with
  | nil => simp [Decode.pack]
  | cons y ys ih => intro acc; simp [Decode.pack,ih,ByteArray.append_assoc]
end Patchelf.Research.NeedCanonical
