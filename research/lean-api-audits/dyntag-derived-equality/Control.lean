import Patchelf.Elf.Basic

open Patchelf.Elf

#check instDecidableEqDynTag
#print axioms instDecidableEqDynTag

example : decide (DynTag.needed = .runpath) = false := rfl
example : decide (DynTag.needed = .needed) = true := rfl
example (n : Int64) (h : DynTag.RawDisjoint n) : decide (DynTag.needed = .raw n h) = false := rfl
example (n : Int64) (h : DynTag.RawDisjoint n) : decide (DynTag.raw n h = .needed) = false := rfl
example (n : Int64) (h k : DynTag.RawDisjoint n) : DynTag.raw n h = .raw n k := rfl
example : decide (DynTag.raw 42 (by decide) = .raw (-1) (by decide)) = false := rfl
example : decide (DynTag.raw 42 (by decide) = .raw 42 (by decide)) = true := rfl

theorem equality_by_code (a b : DynTag) : decide (a = b) = decide (a.encode = b.encode) := by
  by_cases eq : a = b
  · simp [eq]
  · have ne : a.encode ≠ b.encode := fun same => eq <|
      (DynTag.decode_encode_dyntag a).symm.trans ((congrArg DynTag.decode same).trans (DynTag.decode_encode_dyntag b))
    simp [eq, ne]

def codecEq (a b : DynTag) : Decidable (a = b) :=
  if h : a.encode = b.encode then
    isTrue <| (DynTag.decode_encode_dyntag a).symm.trans ((congrArg DynTag.decode h).trans (DynTag.decode_encode_dyntag b))
  else isFalse fun e => h (congrArg DynTag.encode e)

example (t : Int64) (h : DynTag.RawDisjoint t) :
    @decide _ (codecEq .needed (.raw t h)) = false := by
  fail_if_success rfl
  simp

def main : IO Unit := do
  let codes : List Int64 := [0,1,5,6,10,4,14,15,29,7,17,23,0x6ffffff0,0x6ffffffe,
    0x6ffffef5,0x6ffffffb,21,42,-1,-9223372036854775808,9223372036854775807,0x6ffffffc]
  let tags := codes.map DynTag.decode
  for a in tags do
    for b in tags do
      unless (a == b) == (a.encode == b.encode) do
        throw <| IO.userError "BEq disagrees with the wire codes"
    unless (tags.filter (· == a)).map DynTag.encode == [a.encode] do
      throw <| IO.userError "unexpected result from tag selection"
  IO.println s!"{codes.length * codes.length} ordered pairs and {codes.length} filter selections passed"
