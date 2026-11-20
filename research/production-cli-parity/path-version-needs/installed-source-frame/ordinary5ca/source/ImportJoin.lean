import MixedImports
import ObjectJoin
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace VersionSupport
abbrev Uses := Array (Nat × Nat × Nat)
def importKey (r : PathNameRole) :=
  (r.layers,r.symbols,r.uses,roots r,r.rows.filter (·.1 == 0x6ffffffc))
def importKeys (s : PathNameSource) := s.worlds.map fun w => (w.1,w.2.map importKey)

private theorem zip_reads (xs ys : List α) (ds : List β) (key : α → κ)
    (left right : α × β → Except String γ) (equal : ys.map key = xs.map key)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, key y = key x → ∀ d, right (y,d) = left (x,d)) :
    (ys.zip ds).mapM right = (xs.zip ds).mapM left := by
  apply mapM_keys (xs.zip ds) (ys.zip ds) (Prod.map key id) right left
  · rw [← List.zip_map_left, ← List.zip_map_left, equal]
  · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy h
    obtain ⟨same,rfl⟩ := Prod.mk.inj h
    exact agree x (List.of_mem_zip hx).1 y (List.of_mem_zip hy).1 same _

abbrev ForImports (src : ByteArray) (ws : Words) (s : PathNameSource) :=
  ∀ w ∈ s.worlds, ∀ r ∈ w.2, (qualifyMixed src ws s.view r).isOk = true

def sourceImports (src : ByteArray) (ws : Words) (s : PathNameSource) :
    Except String (PLift (ForImports src ws s)) := do
  let ⟨all⟩ ← allFacts (fun r => do
    let ⟨_,read⟩ ← StoredNeeded.marked (qualifyMixed src ws s.view r)
    return PLift.up (show (qualifyMixed src ws s.view r).isOk = true by rw [read]; rfl))
      (s.worlds.flatMap Prod.snd)
  return ⟨fun w hw _r hr => all _ (List.mem_flatMap.mpr ⟨w,hw,hr⟩)⟩

theorem importsTransport (s t : PathNameSource) (demands : Meaning)
    (frame : ForImports src ws s) (view : t.view = s.view) (keys : importKeys t = importKeys s) :
    importsAt (emit src ws) t demands = importsAt src s demands := by
  unfold importsAt
  rw [view]
  refine zip_reads s.worlds t.worlds demands.2 (fun w => (w.1,w.2.map importKey)) _ _ keys ?_
  intro w hw z hz eq d
  dsimp only
  obtain ⟨page,roles⟩ := Prod.mk.inj eq
  rw [page]
  congr 1
  apply zip_reads _ _ _ importKey _ _ roles
  intro r hr b hb k req
  simp only [importKey,Prod.mk.injEq] at k
  obtain ⟨layers,names,uses,roots,defs⟩ := k
  exact source_imports (frame w hw r hr) layers names uses roots defs
end VersionSupport
#print axioms VersionSupport.importsTransport
