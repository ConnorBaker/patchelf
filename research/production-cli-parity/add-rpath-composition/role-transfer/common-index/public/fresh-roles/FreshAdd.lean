import StoredSource
import Elected
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI
namespace RoleAppend

/-- The target of the ordinary per-role ADD acceptance test. -/
def expected (arg : ByteArray) (s : PathNameSource) : PathNameMeaning :=
  mapStrings (fun refs => (observePathRole refs).retained ++ #[(29,some
    (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]) s.meaning

private local instance : StoredSections.RowRequest := ⟨fun arg refs =>
  ⟨(observePathRole refs).retained,#[(29,some
    (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]⟩⟩

def fresh (src arg : ByteArray) : Except String ((out : ByteArray) ×
    (q : Receipt src arg out) × {t : PathNameSource // pathNameSource out = .ok (some t) ∧
      normalize t.meaning = expected arg q.source ∧ StoredPreflight.SameSelectors q.source t}) := do
  let ⟨out,q⟩ ← fromOriginal src arg
  let r ← StoredDispatch.resolve src q.words arg
  have same := Option.some.inj (Except.ok.inj (r.before.symm.trans q.elected))
  return ⟨out,q,r.fresh,(congrArg pathNameSource q.emitted).trans r.after, by rw [← same]; exact r.effect, by rw [← same]; exact r.selectors⟩

end RoleAppend
#print axioms RoleAppend.fresh
