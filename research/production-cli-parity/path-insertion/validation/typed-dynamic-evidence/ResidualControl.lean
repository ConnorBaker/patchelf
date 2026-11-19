import TypedDynamicStage
open Patchelf Elf
private def word (n : Nat) : List UInt8 := (List.range 8).map (fun i => UInt8.ofNat (n / 256^i % 256))
private def rows (xs : List (Nat × Nat)) : ByteArray := ⟨(xs.flatMap (fun x => word x.1 ++ word x.2)).toArray⟩
-- The overwritten first NULL and the retained next NULL have different nonzero values.
#eval (Decode.decodeDynamic (rows [(1,0),(0,11),(0,22)]) 0 3).map (fun e => (e.tag.encodeU64.toNat,e.value.toNat))
#eval (Decode.decodeDynamic (rows [(1,0),(29,7),(0,22)]) 0 3).map (fun e => (e.tag.encodeU64.toNat,e.value.toNat))
