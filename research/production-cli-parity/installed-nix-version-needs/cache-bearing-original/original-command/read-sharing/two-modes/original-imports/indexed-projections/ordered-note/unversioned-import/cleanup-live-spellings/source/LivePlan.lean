import LiveFixed
open Patchelf.Elf ClassView StoredNeeded MappedPathSet ResolutionCache.Projection
open Patchelf.Research.Soname
namespace CleanupProof.Live
def covered (spans : List Span) (pos : Nat) := spans.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)

def blocked (src : ByteArray) (ws : Words) (spans : List Span) (os : List (ByteArray × Span)) :=
  os.all fun (old,area) => (List.range old.size).all fun i =>
    let pos := area.pos+i
    covered spans pos || !((window src ws ⟨pos,1⟩)[0]? == old[i]?)

theorem blocked_sound (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (chosen : blocked src ws live os = true) : ∀ old area, (old,area) ∈ os → ∀ i, i < old.size →
      ((emit src ws)[area.pos+i]? == old[i]?) = false ∨ covered live (area.pos+i) = true := by
  intro old area mem i hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp chosen (old,area) mem) i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true] at h
  exact h.elim Or.inr (fun neg => .inl (by simpa only [Bool.not_eq_true',byte_planned src ws valid] using neg))

def fromPools (src : ByteArray) (before target : PathNameSource) (ws : Words) (valid : Licensed src ws [])
    (oldPools newPools : List (PathNameRole × Span)) (seen : pathNameSource (emit src ws) = .ok (some target))
    (oldRead : pools src before = .ok oldPools) (newRead : pools (emit src ws) target = .ok newPools) :
    Except String (PLift ((cleanup src before (emit src ws)).toOption.getD (emit src ws) = emit src ws)) := do
  let ⟨live,spell⟩ ← marked (enroll target newPools [])
  let ⟨os,old⟩ ← marked (oldOccurrences oldPools)
  let ⟨cs,copied⟩ ← marked (copiedOccurrences oldPools newPools os)
  let ⟨safe⟩ ← demand (blocked src ws live cs = true) "unchanged obsolete byte outside live spellings"
  return ⟨fixed src (emit src ws) before target oldPools newPools live os cs seen oldRead
    newRead spell old copied
    (blocked_sound src ws valid safe)⟩

def qualify (src : ByteArray) (before : PathNameSource) (ws : Words)
    (valid : Licensed src ws []) (v : View) (viewOut : view (emit src ws) = .ok v) :
    Except String (PLift ((cleanup src before (emit src ws)).toOption.getD (emit src ws) = emit src ws)) := do
  let ⟨target,seen,_⟩ ← CacheRoles.acquireImage src ws valid v viewOut
  let ⟨oldPools,oldRead⟩ ← marked (pools src before)
  let ⟨newPools,newRead⟩ ← marked (CacheFitImage.poolReads (window src ws)
    (fun layers => target.view.runtimeOrigin (some layers) src) target)
  fromPools src before target ws valid oldPools newPools seen oldRead
    ((CacheFitImage.pools_from_original src ws target valid).trans newRead)
end CleanupProof.Live
#print axioms CleanupProof.Live.qualify
