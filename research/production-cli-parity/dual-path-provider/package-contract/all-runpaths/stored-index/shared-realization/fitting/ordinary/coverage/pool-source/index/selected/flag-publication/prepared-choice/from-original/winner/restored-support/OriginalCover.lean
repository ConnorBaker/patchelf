import ChoiceValidity
open Patchelf Elf ClassView CLI FileTrailer Moved.Publication
namespace Winner

def coverage (src : ByteArray) (pe : ParsedElf) :
    Except String (PLift (((split src pe.elf).holes.filter (hasData src)).isEmpty=true ∨ Restored.Single src pe.elf)) := do
  letI : DecidableEq Interval := decEq
  let xs := (split src pe.elf).holes.filter (hasData src)
  if empty : xs.isEmpty then return ⟨Or.inl empty⟩ else do
    let some r := xs[0]? | throw "missing populated interval"
    if single : xs=#[r] ∧ 64≤r.start ∧ r.start≤r.stop ∧ r.stop≤src.size then
      return ⟨Or.inr ⟨r,single⟩⟩
    else throw "outside original single-hole coverage"
where
  decEq : DecidableEq Interval := fun a b => by cases a;cases b; simp only [Interval.mk.injEq];infer_instance

def covered (src raw : ByteArray) : Except String {r : Moved.Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ Outcome src raw r.move.before pe (r.move.clean,some r.move.clean)} := do
  let ⟨r,law⟩ ← validFromOriginal src raw
  match parsed : parse src with
  | .error _ => throw "original parse"
  | .ok pe =>
    let ⟨supported⟩ ← coverage src pe
    return ⟨r,by
      obtain ⟨e,original,run⟩ := law
      rw [parsed] at original
      cases original;exact ⟨pe,rfl,run supported⟩⟩
end Winner
