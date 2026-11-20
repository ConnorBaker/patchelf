import Patchelf.Elf.MappedRequirements
namespace Patchelf.Elf.MappedRequirements.CountedTraversal
open ClassView StoredNeeded
private def step (v : View) (bs : ByteArray) (layers : List LoadPages) (pool : StringTable)
    (va rem : Nat) : Except String ((Nat × Auxiliary) × Nat) := do
  need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
  let raw ← v.runtimeBytes (some layers) bs va 16
  StoredNeeded.auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (rem == 0)
def reference (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (va : Nat) : Nat → Except String (List (Nat × Auxiliary) × List Span)
  | 0 => pure ([],[])
  | n+1 => do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let (aux,next) ← StoredNeeded.auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n == 0)
    let (tail,reads) ← reference v bs layers pool (va+next) n
    return (aux::tail,⟨va,16⟩::reads)

private abbrev Acc := Nat × List (Nat × Auxiliary) × List Span
private def advance (v : View) (bs : ByteArray) (layers : List LoadPages) (pool : StringTable)
    (n i : Nat) (s : Acc) : Except String (ForInStep Acc) := do
  let (a,next) ← step v bs layers pool s.1 (n-1-i)
  return .yield (s.1+next, a::s.2.1, ⟨s.1,16⟩::s.2.2)
private def finish (s : Acc) := (s.2.1.reverse,s.2.2.reverse)
private def rangeAux (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start n : Nat) : Except String (List (Nat × Auxiliary) × List Span) :=
  finish <$> forIn [:n] (start,[],[]) (advance v bs layers pool n)
private theorem one (v bs ls pool va n) : reference v bs ls pool va (n+1) = (do
    let (a,next) ← step v bs ls pool va n
    let (as,rs) ← reference v bs ls pool (va+next) n
    return (a::as,⟨va,16⟩::rs)) := by
  simp only [reference,step,bind_assoc]
private theorem walk (v bs ls pool n) (k i va : Nat) (as : List (Nat × Auxiliary)) (rs : List Span) (len : n=i+k) :
    (finish <$> forIn (List.range' i k) (va,as,rs) (advance v bs ls pool n)) =
    ((fun (a,r) => (as.reverse ++ a, rs.reverse ++ r)) <$> reference v bs ls pool va k) := by
  induction k generalizing i va as rs with
  | zero => simp [reference,finish]
  | succ k ih =>
    have h : n-1-i=k := by omega
    simp only [List.range'_succ,List.forIn_cons,one,advance,h]
    cases e : step v bs ls pool va k with
    | error msg => rfl
    | ok p =>
      obtain ⟨a,next⟩ := p
      change (finish <$> forIn (List.range' (i+1) k) (va+next, a::as, ⟨va,16⟩::rs) _) = _
      rw [ih (i+1) (va+next) (a::as) (⟨va,16⟩::rs) (by omega)]
      cases tail : reference v bs ls pool (va+next) k <;> simp [List.append_assoc, Bind.bind, Except.bind, Functor.map, Except.map, tail, Pure.pure, Except.pure]
private theorem rangeAux_eq : rangeAux = reference := by
  funext v bs ls pool va n
  unfold rangeAux
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using walk v bs ls pool n n 0 va [] [] (by omega)
theorem auxiliaryValues_eq_reference : auxiliaryValues = reference := by
  rw [← rangeAux_eq]
  funext v bs ls pool va n
  unfold auxiliaryValues rangeAux advance step finish
  simp only [bind_assoc]
  rfl

theorem auxiliaryValues_succ (v bs ls pool va n) :
    auxiliaryValues v bs ls pool va (n+1) = (do
      need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
      let raw ← v.runtimeBytes (some ls) bs va 16
      let (aux,next) ← StoredNeeded.auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n == 0)
      let (tail,reads) ← auxiliaryValues v bs ls pool (va+next) n
      return (aux::tail,⟨va,16⟩::reads)) := by
  simp only [auxiliaryValues_eq_reference,reference]
#print axioms auxiliaryValues_succ
end Patchelf.Elf.MappedRequirements.CountedTraversal
