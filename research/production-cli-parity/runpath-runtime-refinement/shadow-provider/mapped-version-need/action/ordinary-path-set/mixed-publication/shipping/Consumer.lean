import Winner
open Patchelf.Elf ClassView StoredNeeded MappedRequirements VersionReference NeededReplacement
namespace Mixed
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
theorem winner_action (src : ByteArray) (s : Source) (ps : List Names)
    (original : elect src = .ok (some s)) (owners : interpret src = .ok obs)
    (one : effectivePairs ps s.dependencies = [(old,text)]) (fixed : fixedPath s req ps = .ok ())
    (produced : foreignReplaceWithSpelling src ps page = .ok out) :
    RoleRequest src out req ps stringRefTag ∧ ∃ t, elect out = .ok (some t) ∧
      meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) ps ∧
      ∀ r i, atOrdinal t [] r i = (atOrdinal s [] r i).map (mapBinding (rename ps)) := by
  have keep := (winner_checked original owners one produced).1
  obtain ⟨t,e,eq⟩ := agrees_of_check keep
  refine ⟨published_roles original fixed keep,t,e,?_,ordinal_checked s t eq⟩
  change ((_ && (_ && (_ && _))) = true) at eq
  simp only [Bool.and_eq_true] at eq
  exact (eq_of_beq eq.2.2.1).symm

/-- The qualifier reads only the original. Its guarantee applies to every
successful priority choice, including a repaired fitted or a fallback writer. -/
def sourceAction (src : ByteArray) (old text : ByteArray) (req : Option (Nat × ByteArray)) :
    Except String {s : Source // elect src = .ok (some s) ∧ ∀ page out,
      foreignReplaceWithSpelling src [(old,text)] page = .ok out →
      RoleRequest src out req [(old,text)] stringRefTag ∧ ∃ t, elect out = .ok (some t) ∧
        meaning (t.roles.map (·.requirements)) [] = meaning (s.roles.map (·.requirements)) [(old,text)] ∧
        ∀ r i, atOrdinal t [] r i = (atOrdinal s [] r i).map (mapBinding (rename [(old,text)]))} := do
  let ps := [(old,text)]
  let ⟨opt,read⟩ ← marked (elect src)
  let some s := opt | throw "missing i386 replacement roles"
  let ⟨_,owners⟩ ← marked (interpret src)
  if one : effectivePairs ps s.dependencies = [(old,text)] then
    let ⟨(),fixed⟩ ← marked (fixedPath s req ps)
    return ⟨s,read,fun _ _ produced => winner_action src s ps read owners one fixed produced⟩
  else throw "expected one effective original dependency"
end Mixed
#print axioms Mixed.winner_action
