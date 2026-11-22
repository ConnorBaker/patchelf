import CountsForRows
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning

def counts (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages)
    (old : Array (Nat × Nat)) (idx : Nat) :
    E {c // v.runtimeNameCounts64 src ls old = .ok c ∧
      v.runtimeNameCounts64 (emit src ws) ls (planned old idx) = .ok c} := do
  let ⟨c,h⟩ ← marked (v.runtimeNameCounts64 src ls old)
  let ⟨same⟩ ← RuntimePathStop.countsForRows v src ws ls old (planned old idx)
  return ⟨c,h,same.trans h⟩

end StoredMeaning
#print axioms StoredMeaning.counts
