import RuntimeSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport
open PathVersionNeeds MappedRequirements

abbrev tags (r : PathNameRole) := r.rows.filter (·.1 == 0x6ffffffe)
abbrev RoleKey := List LoadPages × Array (Nat × Nat) × ByteArray
def key (r : PathNameRole) : RoleKey := (r.layers,tags r,r.pool)
def keys (s : PathNameSource) := s.worlds.map fun (p,rs) => (p,rs.map key)
def keyRead (src : ByteArray) (v : View) (k : RoleKey) : Except String (List Demand) := do
  let entries ← (do
    if k.2.1.isEmpty then return []
    let #[(_,start)] := k.2.1 | throw "duplicate runtime VERNEED"
    readDemandChain v src k.1 ⟨k.2.2⟩ start)
  return entries.map (fun e => demand e.provider e.requirement)

theorem role_key (v : View) (src : ByteArray) (r : PathNameRole) :
    role src v r = keyRead src v (key r) := rfl

def projected (src : ByteArray) (v : View) (rows : List (Nat × List RoleKey)) : Except String Meaning := do
  let linked ← sections src v
  let worlds ← rows.mapM fun (p,rs) => do return (p,← rs.mapM (keyRead src v))
  return (linked,worlds)

theorem projection (src : ByteArray) (s : PathNameSource) :
    atSource src s = projected src s.view (keys s) := by
  simp only [atSource,projected,keys,List.mapM_map,Function.comp_def]
  rfl

structure SourceFrame (src : ByteArray) (ws : Words) (s : PathNameSource) : Prop where
  sections : ∀ p ∈ s.view.sections.zipIdx, p.1.kind = 0x6ffffffe → EntryResource s.view src ws p.1 p.2
  mapped : ∀ world ∈ keys s, ∀ k ∈ world.2, ∃ t a, ∃ domain : List Nat, k.2.1 = #[(t,a)] ∧ a ∈ domain ∧
    ∀ va ∈ domain, Nonempty (StepData s.view src ws k.1 ⟨k.2.2⟩ domain va)

theorem source_projected (frame : SourceFrame src ws s) :
    projected (emit src ws) s.view (keys s) = atSource src s := by
  rw [projection]
  unfold projected
  rw [sections_eq _ _ _ frame.sections]
  congr 1
  funext linked
  congr 1
  apply mappedEq
  intro w hw
  obtain ⟨p,rs⟩ := w
  dsimp only
  congr 1
  apply mappedEq
  intro k hk
  obtain ⟨t,a,domain,single,initial,steps⟩ := frame.mapped (p,rs) hw k hk
  rcases k with ⟨ls,rows,pool⟩
  dsimp only at single initial steps
  subst rows
  change (do let entries ← readDemandChain s.view (emit src ws) ls ⟨pool⟩ a; return entries.map _) =
    (do let entries ← readDemandChain s.view src ls ⟨pool⟩ a; return entries.map _)
  rw [chain_eq _ _ _ _ _ _ _ initial (fun va hv => Classical.choice (steps va hv))]

local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

deriving instance ReflBEq for VersionReference.Request
deriving instance ReflBEq for VersionReference.Binding
deriving instance ReflBEq for PathVersionNeeds.Import

theorem reopened {target : PathNameSource} (frame : SourceFrame src ws s) (old : atSource src s = .ok demands)
    (v : target.view = s.view) (k : keys target = keys s)
    (beforeI : importsAt src s demands = .ok bindings)
    (afterI : importsAt (emit src ws) target demands = .ok bindings) :
    atSource (emit src ws) target = .ok demands ∧ check src s (emit src ws) target = .ok () := by
  have after : atSource (emit src ws) target = .ok demands := by
    rw [projection,v,k,source_projected frame,old]
  refine ⟨after,?_⟩
  unfold check
  split
  · rfl
  · simp [old,after,compareReadings,beforeI,afterI,need,bind,Except.bind,pure,Except.pure]
end VersionSupport
#print axioms VersionSupport.reopened
