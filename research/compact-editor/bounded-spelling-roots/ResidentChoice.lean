import ElfTheory.Addition

namespace ElfTheory
open Editor Editor.Header

private def oldMatch (t name : ByteArray) (i : Nat) : Bool :=
  (Spelling.requirements 0 t.size i name).any fun q =>
    q.all fun (p,b) => p.read (fun j => t[j]?.getD 0) == b

private theorem old_iff : oldMatch t n i ↔ Indirect.spelling t i = some n := by
  have same := Spelling.pool_file t 0 t.size (by omega)
  simp at same
  rw [← show Spelling.atIndex 0 t.size i (fun j => t[j]?.getD 0) = Indirect.spelling t i by
    rw [Spelling.atIndex]; exact congrArg (fun b => Indirect.spelling b i) same,Spelling.at_iff]
  cases h : Spelling.requirements 0 t.size i n <;> simp [oldMatch,h,Coordinates.Satisfies,Prod.forall]

private def oldResident (src : ByteArray) (held : List Area) (f : Format) (pos : Nat) (ts : List ByteArray)
    (want : ByteArray → ByteArray) :=
  let limit := (ts.headD .empty).size
  let views := ts.map fun t => (t,want t)
  ((f.read src pos f.width).toOption.toList ++ List.range limit).find? fun i =>
    i < limit && views.all (fun (t,n) => oldMatch t n i) && Addition.wordFits src held f pos i

theorem sameChoice (src : ByteArray) (held : List Area) (f : Format) (pos : Nat) (ts : List ByteArray)
    (want : ByteArray → ByteArray) :
    Addition.resident? src held f pos ts want = oldResident src held f pos ts want := by
  unfold Addition.resident? oldResident
  simp only [List.all_map,Function.comp_def]
  congr 1
  funext i
  congr 2
  apply congrArg (ts.all ·)
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [old_iff,Spelling.table_iff]
  change ((if 0 ∈ (want t).data then none else some ((want t).push 0)).any
    (fun bytes => t.extract i (i+bytes.size) == bytes)) = true ↔ _
  by_cases h : 0 ∈ (want t).data <;> simp [h]
end ElfTheory
