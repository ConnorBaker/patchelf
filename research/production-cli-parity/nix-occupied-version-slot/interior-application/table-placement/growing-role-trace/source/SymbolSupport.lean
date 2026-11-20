import Patchelf.Elf.StoredRunpathReader
import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames

/-- Read the original spelling and license precisely its bytes through its first NUL
    in the planned pool. The planned spelling itself is never decoded. -/
def preserveLookup (oldPool plannedPool : ByteArray) (i : Nat) : Except String
    (PLift ((StringTable.mk plannedPool).lookup i = (StringTable.mk oldPool).lookup i)) := do
  match seen : (StringTable.mk oldPool).lookup i with
  | none => throw "missing original C string"
  | some raw =>
    let stop := i+raw.size+1
    if ho : oldPool.extract i stop = raw.push 0 then
      if hp : plannedPool.extract i stop = raw.push 0 then
        return ⟨((StringTable.lookup_of_stored_bytes _ _ _ hp).trans
          (StringTable.lookup_of_stored_bytes _ _ _ ho).symm).trans seen⟩
      else throw "changed bytes in original C string"
    else throw "invalid original C string"

private def allRows (p : Nat → Prop) (check : (i : Nat) → Except String (PLift (p i))) :
    (xs : List Nat) → Except String (PLift (∀ x ∈ xs, p x))
  | [] => return ⟨by simp⟩
  | x::xs => do
    let ⟨head⟩ ← check x
    let ⟨tail⟩ ← allRows p check xs
    return ⟨fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ head) (tail i)⟩

private theorem mappedRows {g h : Nat → Except String α} (xs : List Nat)
    (eq : ∀ i ∈ xs, g i = h i) : xs.mapM g = xs.mapM h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,eq x List.mem_cons_self,ih (fun i hi => eq i (List.mem_cons_of_mem _ hi))]

private def nameAt (f : Format) (table pool : ByteArray) (i : Nat) : Except String (Option ByteArray) := do
  let name := f.field table f.symbol (i*f.symbol.size) .name
  if name == 0 then return none
  let some text := (StringTable.mk pool).lookup name | throw "invalid dynamic symbol name"
  return some text

def symbolNames (f : Format) (oldTable oldPool newTable plannedPool : ByteArray) : Except String
    (PLift (StoredRunpath.names f newTable plannedPool = StoredRunpath.names f oldTable oldPool)) := do
  let n := oldTable.size/f.symbol.size
  if hn : newTable.size/f.symbol.size = n then
    let ⟨rows⟩ ← allRows (fun i => nameAt f newTable plannedPool i = nameAt f oldTable oldPool i) (fun i => do
      let ix := f.field oldTable f.symbol (i*f.symbol.size) .name
      if hv : f.field newTable f.symbol (i*f.symbol.size) .name = ix then
        if hz : ix = 0 then return ⟨by simp [nameAt,hv,hz,show f.field oldTable f.symbol (i*f.symbol.size) .name = 0 from hz]⟩
        else
          let ⟨same⟩ ← preserveLookup oldPool plannedPool ix
          return ⟨by simp only [nameAt,hv,show f.field oldTable f.symbol (i*f.symbol.size) .name = ix from rfl,same]⟩
      else throw "changed st_name index") (List.range n)
    return ⟨by
      change (Array.range _).mapM (nameAt f newTable plannedPool) = (Array.range _).mapM (nameAt f oldTable oldPool)
      rw [hn]
      simp only [Array.mapM_eq_mapM_toList,Array.toList_range]
      rw [mappedRows _ rows]⟩
  else throw "changed symbol count"
end FixedOrigin.GrowingNames
#print axioms FixedOrigin.GrowingNames.symbolNames
