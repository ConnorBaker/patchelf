import NominalAcquire
import ObjectWorlds
open Patchelf.Elf ClassView StoredNeeded Encoder
open FixedOrigin.Version
namespace FixedOrigin.Objects

def inFile (size : Nat) (objects : List ObjectLocation) : Prop :=
  ∀ obj ∈ objects, obj.file.all (·.within size) = true

private theorem checkFile (dst : ByteArray) (objects : List ObjectLocation) (fit : inFile dst.size objects) :
    forIn objects PUnit.unit (fun obj _ => do
      need (obj.file.all (·.within dst.size)) "object outside source file"
      pure (ForInStep.yield PUnit.unit)) = (pure PUnit.unit : Except String PUnit) := by
  induction objects with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons,fit a (by simp),need,↓reduceIte,pure,Except.pure,bind,Except.bind]
    exact ih (fun o h => fit o (by simp [h]))

def linkedValues (dst : ByteArray) (s : PathNameSource) (objects : List ObjectLocation) :=
  fileValues dst objects ++ (MappedPathSet.structuredObjects dst s).map (fun (i,j) => (i,j,none))

theorem joined (src dst : ByteArray) (s t : PathNameSource) (as bs : List ObjectLocation)
    (old : MappedPathSet.pathObjects src s = .ok as) (new : MappedPathSet.pathObjects dst t = .ok bs)
    (oldFit : inFile src.size as) (newFit : inFile dst.size bs)
    (linked : linkedValues src s as = linkedValues dst t bs)
    (worlds : s.worlds.mapM (worldValues src s as) = t.worlds.mapM (worldValues dst t bs)) :
    MappedPathSet.initialObjectsAt src s = MappedPathSet.initialObjectsAt dst t := by
  have a := checkFile src as oldFit
  have b := checkFile dst bs newFit
  simp only [MappedPathSet.initialObjectsAt,old,new,bind,Except.bind]
  simp only [bind,Except.bind] at a b
  rw [a,b]
  simp only [pure,Except.pure]
  change (do let ws ← s.worlds.mapM (worldValues src s as); pure (linkedValues src s as,ws)) =
    (do let ws ← t.worlds.mapM (worldValues dst t bs); pure (linkedValues dst t bs,ws))
  rw [linked,worlds]

structure Nominal (dst : ByteArray) (s : PathNameSource) where
  objects : List ObjectLocation
  read : MappedPathSet.pathObjects dst s = .ok objects
  marked : List (Nat × Nat)
  markRead : MappedPathSet.structuredObjects dst s = marked
  fits : inFile dst.size objects

def fileFit (q : Output dst) (objects : List ObjectLocation) : Except String (PLift (inFile dst.size objects)) := do
  let ⟨fits⟩ ← VersionSupport.allFacts (P := fun obj : ObjectLocation => obj.file.all (·.within q.size) = true)
    (fun obj => ensure (obj.file.all (·.within q.size) = true) "object beyond planned file") objects
  return ⟨by simpa only [q.bound] using fits⟩

def rawNominal (t : ElfFile) (s : PathNameSource) : Except String (Nominal (encodeBody t) s) := do
  let ⟨objects,read⟩ ← nominal t s
  let ⟨fits⟩ ← fileFit (encoded t) objects
  return ⟨objects,read,markers (plannedRead t s.view) s,planned_markers.symm,fits⟩

def filledNominal (src : ByteArray) (t : ElfFile) (p n : Nat) (s : PathNameSource)
    (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t) :
    Except String (Nominal (src.copySlice p (encodeBody t) p n) s) := do
  let ⟨clear⟩ ← metaClear t p n s.view
  let ⟨objects,read⟩ ← nominal t s
  let ⟨fits⟩ ← fileFit (filled src t p n old room) objects
  let h := filled_nominal clear old room
  return ⟨objects,h.1.trans read,markers (plannedRead t s.view) s,h.2.trans planned_markers.symm,fits⟩

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.joined
