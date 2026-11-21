import Patchelf.CLI.Flags
import Std.Data.HashMap.Lemmas

namespace Patchelf.CLI.NeededIndex
open Patchelf.Elf ClassView StoredNeeded

def bucketSolve (src : ByteArray) (f : Format) (ds : List Demand) (holds : List Span) : Except String Words := do
  let groups := ds.groupByKey Prod.fst
  (ds.map Prod.fst).eraseDups.mapM fun p => do
    let a::bs := (groups[p]?.getD []).map Prod.snd | throw "no dependency slot"
    let cell := f.dynamic.locate .value p
    let hold := holds.any fun s => s.pos ≤ cell.pos && cell.pos + cell.len ≤ s.pos + s.len
    let some n := choose a bs (f.read src cell.pos cell.len) hold | throw "no common dependency index"
    f.stringWord src p 1 n

theorem bucket (ds : List Demand) (p : Nat) :
    ((ds.groupByKey Prod.fst)[p]?.getD []) = ds.filter (·.1 == p) := by
  induction ds with
  | nil => simp [List.groupByKey]
  | cons x xs ih =>
    simp only [List.groupByKey, List.foldr_cons, Std.HashMap.getElem?_alter, List.filter_cons]
    split <;> rename_i h
    · simp_all [beq_iff_eq, List.groupByKey]
    · simp_all [List.groupByKey]

theorem exactSolve : bucketSolve src f ds holds = solve src f ds holds := by
  simp only [bucketSolve,solve,bucket]
  rfl

theorem exactWrite : (bucketSolve src f ds reads >>= fun ws => DynamicRows.write src ws reads) =
    (solve src f ds reads >>= fun ws => DynamicRows.write src ws reads) := by rw [exactSolve]
end Patchelf.CLI.NeededIndex
