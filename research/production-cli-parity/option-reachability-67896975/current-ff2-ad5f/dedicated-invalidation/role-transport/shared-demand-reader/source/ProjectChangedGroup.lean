import ProjectFile
import Refinement
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
open ClassView.NeededRoleRows VersionWord.Joint
namespace MixedStorage
set_option linter.unusedSimpArgs false

theorem origin_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (va n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) va n = v.runtimeOrigin (some ls) src va n := by
  simp [View.runtimeOrigin,bind,Except.bind]

def chunk (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages)
    (valid : Licensed src ws []) (va : Nat) :
    Except String {raw // v.runtimeBytes (some ls) (emit src ws) va 16 = .ok raw} := do
  let ⟨s,origin⟩ ← record (v.runtimeOrigin (some ls) src va 16)
  let ⟨fit⟩ ← needProof (s.pos+s.len ≤ src.size) "version record outside source"
  return ⟨poolCells src ws s,by simp [View.runtimeBytes,origin_eq,origin,poolCells_emitted valid fit,pure,Except.pure]⟩

def group (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (valid : Licensed src ws [])
    (rows : Array (Nat × Nat)) (pool : ByteArray) : Except String (ProjectedGroup v src ls rows pool ws) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  let some (_,va) := tags[0]? | throw "expected runtime VERNEED"
  let ⟨one⟩ ← needProof (tags = #[(0x6ffffffe,va)]) "ambiguous runtime VERNEED"
  let read := fun a => Subtype.val <$> chunk v src ws ls valid a
  let ⟨entries,seen⟩ ← record (Trial.demandWith v.format src.size read ⟨pool⟩ va)
  let ⟨oneParent⟩ ← needProof (entries.length = 1) "expected one version parent"
  have actual : readDemandChain v (emit src ws) ls ⟨pool⟩ va = .ok entries := by
    rw [Trial.sameChain,emit_size]
    apply Trial.demandRefines _ _ _ _ _ _ _ entries seen
    intro a raw hit
    cases h : chunk v src ws ls valid a with
    | error => simp [read,h,Functor.map,Except.map] at hit
    | ok b => simp [read,h,Functor.map,Except.map] at hit; exact hit ▸ b.property
  let ⟨xs,ok⟩ ← record (entries.mapM (Trial.materialize src.size (v.runtimeOrigin (some ls) src) ⟨pool⟩))
  return ⟨xs,by
    unfold atRows; rw [show rows.filter (·.1 == 0x6ffffffe) = _ from one]
    change readChain v (emit src ws) ls ⟨pool⟩ va = _
    rw [Trial.chain_eq]
    rw [actual]; dsimp only [bind,Except.bind]
    simpa only [emit_size,show v.runtimeOrigin (some ls) (emit src ws)=v.runtimeOrigin (some ls) src from
      funext (fun a => funext (origin_eq v src ws ls a))] using ok⟩
end MixedStorage
#print axioms MixedStorage.group
