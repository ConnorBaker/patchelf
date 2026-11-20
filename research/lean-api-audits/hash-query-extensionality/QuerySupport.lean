import Query
import HashSupport

namespace ElfDenotation.Symbols
open SymbolHash

def View.bucketsEnd (v : View n) (file : File n) : HashKind → Bool
  | .sysv => (v.sysvTable file.bytes).bucketMisses
  | .gnu => (v.gnuTable file.bytes).bucketMisses

/-- Original ordinal/name/chain evidence. Failure to qualify says nothing about equality. -/
def queryNames (file : File n) (kind : HashKind) : Check (List Name) := do
  let v ← discover file
  let names ← v.names file
  unless v.bucketsEnd file kind do throw "hash chains not certified to terminate"
  return names.toList

theorem lookup_miss (file : File n) (kind : HashKind) (ctx : QueryContext)
    (acquired : queryNames file kind = .ok names) (absent : q ∉ names) :
    lookup file kind ctx q = .ok [] := by
  unfold queryNames at acquired
  cases hv : discover file with
  | error e => simp [hv,bind,Except.bind] at acquired
  | ok v =>
    cases hn : v.names file with
    | error e => simp [hv,hn,bind,Except.bind] at acquired
    | ok labels =>
      by_cases valid : v.bucketsEnd file kind
      · simp [hv,hn,valid,bind,Except.bind,pure,Except.pure] at acquired
        subst names
        unfold lookup lookupAt
        simp only [hv,hn,bind,Except.bind]
        have miss : ∀ i (hi : i < v.count), labels.get ⟨i,hi⟩ ≠ q := by
          intro i hi eq
          apply absent
          rw [← eq]
          exact Vector.mem_toList_iff.mpr (Vector.getElem_mem ..)
        cases kind with
        | sysv =>
          apply SysV.miss _ _ _ _ _ valid
          intro i hi
          change i < v.count at hi
          simpa [hi] using miss i hi
        | gnu =>
          apply GNU.miss _ _ _ _ _ valid
          intro i hi
          change i < v.count at hi
          simpa [hi] using miss i hi
      · simp [hv,hn,valid,bind,Except.bind,throw] at acquired

/-- Ordered candidate equality for all byte-name queries in the two supplied contexts.
Queries and views on each side are independently selected from their own original bytes. -/
def equalQueries (a : File n) (b : File m) (ak bk : HashKind) (ac bc : QueryContext) :
    Check Bool := do
  let xs ← queryNames a ak
  let ys ← queryNames b bk
  return agreeOnNames xs ys (lookup a ak ac) (lookup b bk bc)

theorem equalQueries_iff (a : File n) (b : File m) (ak bk : HashKind) (ac bc : QueryContext)
    (ha : queryNames a ak = .ok xs) (hb : queryNames b bk = .ok ys) :
    equalQueries a b ak bk ac bc = .ok true ↔ ∀ q, lookup a ak ac q = lookup b bk bc q := by
  simp only [equalQueries,ha,hb,bind,Except.bind,pure,Except.pure,Except.ok.injEq]
  exact agreeOnNames_iff _ _ _ _ (fun _ => lookup_miss _ _ _ ha) (fun _ => lookup_miss _ _ _ hb)
end ElfDenotation.Symbols
