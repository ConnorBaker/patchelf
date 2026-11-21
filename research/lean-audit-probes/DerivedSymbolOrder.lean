import Mathlib.Data.Fin.Tuple.Sort

-- A denotational sketch only: stable identities refer to entries, not names.
-- This is not a complete ELF encoder or a loader-equivalence theorem.
structure SymbolicSymbols (n : Nat) where
  value : Fin n → Nat
  bucket : Fin n → Nat
  references : Array (Fin n)

structure CompiledSymbols (n : Nat) where
  value : Fin n → Nat
  indices : Array (Fin n)

-- Tuple.sort maps NEW positions to OLD stable identities.  Its inverse is
-- computed constructively and assigns each identity its emitted index.
def compileSymbols {n : Nat} (s : SymbolicSymbols n) : CompiledSymbols n :=
  let newToOld := Tuple.sort s.bucket
  { value := s.value ∘ newToOld
    indices := s.references.map newToOld.symm }

theorem compileSymbols_reference {n : Nat} (s : SymbolicSymbols n)
    (i : Nat) (h : i < s.references.size) :
    (compileSymbols s).value ((compileSymbols s).indices[i]'(by simpa [compileSymbols] using h)) =
      s.value (s.references[i]'h) := by
  simp [compileSymbols, Function.comp_def]

-- Both directions execute; no classical choice or noncomputable declaration.
#eval (List.finRange 5).map fun i => (Tuple.sort (fun j : Fin 5 => j.val % 3) i).val
#eval (List.finRange 5).map fun i => ((Tuple.sort (fun j : Fin 5 => j.val % 3)).symm i).val
#eval (compileSymbols {
  value := fun i : Fin 5 => 10 + i.val
  bucket := fun i => i.val % 3
  references := #[0, 1, 2, 3, 4] }).indices.map Fin.val
