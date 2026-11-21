import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView

namespace OrderedReadback

abbrev Rows := Array (Nat × Nat)
def f : Format := ⟨true,false⟩
def encode (rs : Rows) := rs.foldl (fun bs (t,v) =>
  bs ++ Writer.writeU64 t.toUInt64 ++ Writer.writeU64 v.toUInt64) ByteArray.empty
def native (bs : ByteArray) (cap : Nat) : Rows :=
  (Decode.decodeDynamic bs 0 cap).map fun r => (r.tag.encodeU64.toNat,r.value.toNat)
def check (p : Bool) (msg : String) : Except String Unit :=
  unless p do throw msg

def cases : Except String Unit := do
  let src := encode #[(14,7),(29,7),(14,7),(29,7),(0,9),(1,8)]
  let area : Span := ⟨0,src.size⟩
  let rs ← f.rows src area
  let selected := lastTag? (Array.range rs.size) (fun i => rs[i]!.1) 14
  let ws ← f.placeRow src area rs selected 14 33 []
  let out ← DynamicRows.write src ws []
  check (selected == some 2 && (← f.rows out area) == #[(14,7),(29,7),(14,33),(29,7)]) "stored SONAME"
  let retag := Encoder.splice src 48 (Writer.writeU64 15)
  check (native retag 6 == #[(14,7),(29,7),(14,7),(15,7),(0,9)]) "retag"
  let freshTerm := Encoder.splice src 72 (Writer.writeU64 91)
  check ((← f.rows freshTerm area) == rs && native freshTerm 6 != native src 6) "terminator operand"
  let hide := Encoder.splice src 16 (Writer.writeU64 0)
  check ((← f.rows hide area) == #[(14,7)] && native hide 6 == #[(14,7),(0,7)]) "early stop"
  let unstop := Encoder.splice src 64 (Writer.writeU64 14)
  check (match f.rows unstop area with | .error "unterminated dynamic table" => true | _ => false) "missing stop"
  check ((native unstop 6).size == 6 && (native unstop 6)[5]? == some (1,8)) "exposed trailing dependency"

end OrderedReadback

#eval show IO Unit from IO.ofExcept OrderedReadback.cases
