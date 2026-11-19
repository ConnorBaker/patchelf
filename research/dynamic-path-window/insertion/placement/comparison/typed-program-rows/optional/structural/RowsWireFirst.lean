import RowsWireColumns
namespace ElfDenotation.GapProgramAction.Bridge
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore SharedDefinitionProbe
open GapInsertion SharedDocument

theorem row_first (h : row rx rw relro ri wi li di poolSize dynSize backing i p = .ok t) :
    t.kind = p.kind ∧ t.flags = p.flags := by
  unfold row at h
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  repeat' first | split at h | cases h
  all_goals exact ⟨rfl,rfl⟩

def firstColumn (p : Program) (flags : Bool) := if flags then p.flags else p.kind

theorem interpret_first (order : ByteOrder) (raw : Fin 56 → UInt8) (flags : Bool) :
    firstColumn (programInterpret ⟨.elf64,order⟩ raw) flags =
      scalar order 4 (fun k => raw ⟨(if flags then 4 else 0)+k.val,by cases flags <;> have := k.isLt <;> simp <;> omega⟩) := by
  cases flags <;> apply congrArg (scalar order 4) <;> funext k <;> apply congrArg raw <;> apply Fin.ext
  · change k.val = 0+k.val
    omega
  · rfl

theorem writeLanes_miss (order : ByteOrder) (writes : List (Nat × Nat)) (seed : Nat → Bytes8)
    (q : Nat) (miss : ∀ entry ∈ writes, q ≠ entry.1) :
    writeLanes order writes seed q = seed q := by
  induction writes generalizing seed with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨l,v⟩
    simp only [writeLanes]
    rw [ih _ (fun e he => miss e (List.mem_cons_of_mem _ he)),ite_eq_right (miss _ List.mem_cons_self)]

end ElfDenotation.GapProgramAction.Bridge
