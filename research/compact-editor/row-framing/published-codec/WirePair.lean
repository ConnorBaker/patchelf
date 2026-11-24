import Editor.Header
import Binary.Get
import Binary.Put
import Binary.Deriving

namespace Editor.WirePair
open Binary

structure Row (word : Type) where
  tag : word
  value : word
  deriving Encode, Decode

private abbrev Codec := (ByteArray → Except String (Nat × Nat)) × (Nat × Nat → ByteArray)

private def via [Decode α] [Encode α] (nat : α → Nat) (word : Nat → α) : Codec :=
  (fun bs => ((get (α := Row α)).run bs).toExcept.mapError (fun _ => "truncated ELF field") |>.map
    (fun r => (nat r.tag,nat r.value)),
   fun (t,v) => (put (Row.mk (word t) (word v))).run)

open scoped Binary.Primitive.LE in
private def little (wide : Bool) : Codec :=
  if wide then via UInt64.toNat Nat.toUInt64 else via UInt32.toNat Nat.toUInt32

open scoped Binary.Primitive.BE in
private def big (wide : Bool) : Codec :=
  if wide then via UInt64.toNat Nat.toUInt64 else via UInt32.toNat Nat.toUInt32

def codec (f : Header.Format) : Codec := if f.big then big f.wide else little f.wide
theorem size (f : Header.Format) (r : Nat × Nat) : ((codec f).2 r).size = 2 * f.width := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> rfl
end Editor.WirePair
