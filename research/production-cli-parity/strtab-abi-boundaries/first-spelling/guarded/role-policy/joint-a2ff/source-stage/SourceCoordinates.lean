import RetainedSymbol
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage

def five (hash pool sy : UInt64) : List DynEntry :=
  [⟨.gnuHash,hash⟩, ⟨.strtab,pool⟩, ⟨.symtab,sy⟩, ⟨.strsz,0⟩, ⟨.raw 11 (by decide),24⟩]

def firstCoord (rows : Array (Nat × Nat)) (tag : Nat) :=
  dynamicValue rows tag "first path coordinate" "missing first path coordinate"

def policyOf (rows : Array (Nat × Nat)) (code : Nat) := rows.filter fun row =>
  !([4,5,6,10,11,0x6ffffef5].contains row.1 || row.1 == code)
def hashesOf (rows : Array (Nat × Nat)) := rows.filter fun row => row.1 == 4 || row.1 == 0x6ffffef5

def packed (h p s n c : Nat) : Array (Nat × Nat) :=
  [(0x6ffffef5,h),(5,p),(6,s),(10,n),(11,24),(c,1)].toArray

theorem pack (h p s n : UInt64) (m : Bool) :
    (wirePrefix (five h p s) m n).map pair = packed h.toNat p.toNat s.toNat n.toNat (pathCode m) := by
  cases m <;> simp [five,wirePrefix,pair,syncDtStrszEntry,packed,pathCode] <;> decide

theorem fiveMean (hash pool sy sz : UInt64) (mode : Bool) :
    let w := (wirePrefix (five hash pool sy) mode sz).map pair
    policyOf w (pathCode mode) = #[] ∧
    firstCoord w 5 = .ok pool.toNat ∧ firstCoord w 6 = .ok sy.toNat ∧ firstCoord w 11 = .ok little.symbol.size ∧
    (hashesOf w).isEmpty = false := by
  dsimp only; rw [pack]
  have obtainCoord (a : Array (Nat × Nat)) (tag i v : Nat)
      (ids : (a.zipIdx.filterMap (fun (r,j) => if r.1 == tag then some j else none)) = #[i])
      (at_ : a[i]? = some (tag,v)) : firstCoord a tag = .ok v := by
    have elected : uniqueIndex a (fun r => r.1 == tag) "first path coordinate" = .ok i := by
      unfold uniqueIndex; rw [ids]; rfl
    unfold firstCoord dynamicValue
    rw [elected]
    simp [Bind.bind,Except.bind,at_,pure,Except.pure]
  cases mode <;> refine ⟨?_,obtainCoord _ 5 1 _ ?_ ?_,obtainCoord _ 6 2 _ ?_ ?_,obtainCoord _ 11 4 _ ?_ ?_,?_⟩
  all_goals first
    | apply Array.toList_inj.mp; simp [packed,pathCode,policyOf,List.zipIdx_cons]
    | simp [packed,pathCode,hashesOf]
    | rfl
  all_goals rfl


theorem fiveTags (hash pool sy : UInt64) (d : DynEntry) (mem : d ∈ five hash pool sy) :
    passive d.tag ∧ d.tag.encodeU64.toNat ≠ 0 ∧ stringRefTag d.tag.encodeU64.toNat = false := by
  simp [five] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl,by dsimp only; decide,rfl⟩

end FirstStage
#print axioms FirstStage.fiveMean
