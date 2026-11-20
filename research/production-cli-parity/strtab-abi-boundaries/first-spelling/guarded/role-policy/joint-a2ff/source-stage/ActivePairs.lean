import Normalize
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage

def listed (xs : List DynEntry) (mode : Bool) (z : UInt64) :=
  (xs.toArray.push ⟨if mode then .rpath else .runpath,1⟩).push ⟨.null,z⟩
def wirePrefix (xs : List DynEntry) (mode : Bool) (sz : UInt64) : Array DynEntry :=
  (xs.map (syncDtStrszEntry sz)).toArray.push ⟨if mode then .rpath else .runpath,1⟩

theorem sync_listed (xs : List DynEntry) (mode : Bool) (z sz : UInt64) :
    syncDtStrsz (listed xs mode z) sz = (wirePrefix xs mode sz).push ⟨.null,z⟩ := by
  cases mode <;> simp [syncDtStrsz,listed,wirePrefix,syncDtStrszEntry]

theorem full_pairs (pre : Array DynEntry) (z : UInt64) :
    let payload := writeArray DynEntry.write (pre.push ⟨.null,z⟩)
    (Array.ofFn fun i : Fin pre.size => rowWords little payload i) = pre.map pair ∧
      (rowWords little payload pre.size).1 = 0 := by
  intro payload
  constructor
  · apply Array.ext (by simp)
    intro i hi _
    have bound : i < pre.size := by simpa using hi
    simp only [Array.getElem_ofFn,Array.getElem_map]
    rw [array_pair _ i (by simp [Nat.lt_succ_of_lt bound])]
    simp [Array.getElem_push_lt,bound]
  · dsimp only [payload]; rw [array_pair _ _ (by simp)]
    simp [pair]; rfl

def pathCode (mode : Bool) := if mode then 15 else 29

theorem prefix_meaning (xs : List DynEntry) (m : Bool) (sz : UInt64) (pool : StringTable) (path : ByteArray)
    (noString : ∀ d ∈ xs, stringRefTag d.tag.encodeU64.toNat = false)
    (found : pool.lookup 1 = some path) :
    refStrings pool.bytes ((wirePrefix xs m sz).map pair) = .ok #[(pathCode m,path)] := by
  let pre := xs.map (fun d => pair (syncDtStrszEntry sz d))
  have other : ∀ r ∈ pre, stringRefTag r.1 = false := by
    intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    simpa [pair] using noString d hd
  have read := one_reference pool.bytes path pre (pathCode m) other (by cases m <;> decide) found
  apply Eq.trans _ read
  congr 1
  cases m <;> simp [wirePrefix,pre,pathCode,pair,List.map_map,Function.comp_def] <;> rfl

end FirstStage
#print axioms FirstStage.full_pairs
#print axioms FirstStage.prefix_meaning
