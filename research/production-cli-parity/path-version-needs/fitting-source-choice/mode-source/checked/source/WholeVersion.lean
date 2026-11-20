import FitSelectors
import SectionsChanged
import FitJoin
import ImportJoin
open Patchelf.Elf ClassView StoredNeeded MappedRequirements PathVersionNeeds VersionSupport.PoolRecords
namespace VersionSupport.Fitting
open Patchelf.Research
abbrev ResourceKeys := Span × List LoadPages × DeclaredSymbolNames × Array (Nat × Nat × Nat) × NameWalk.Rs × ByteArray

private def worldMap (f : ResourceKeys → β) (ws : List (Nat × List ResourceKeys)) :=
  ws.map fun w => (w.1,w.2.map f)

theorem objectsOfKeys (h : keys id t = keys rewrite s) : objectWorldKeys t = objectWorldKeys s := by
  let extract := fun (r : ResourceKeys) => (r.1,r.2.1,r.2.2.1.foldl (fun n names => max n names.size) 0,
    dynamicValue r.2.2.2.2.1 6 "ambiguous object symbols" "missing object symbols")
  simpa only [worldMap,keys,keyed,objectWorldKeys,objectKey,List.map_map,Function.comp_def,extract,dynamic_nonPath _ 6 _ _ (by decide)] using congrArg (worldMap extract) h

theorem importsOfKeys (h : keys id t = keys rewrite s) : importKeys t = importKeys s := by
  let extract := fun (r : ResourceKeys) => (r.2.1,r.2.2.1,r.2.2.2.1,
    r.2.2.2.2.1.filter (fun a => a.1 == 6 || a.1 == 0x6ffffff0),r.2.2.2.2.1.filter (·.1 == 0x6ffffffc))
  have imports (r : NameWalk.Rs) := filter_nonPath r (fun a => a.1 == 6 || a.1 == 0x6ffffff0)
    (by intro a h; simp only [Bool.or_eq_true,beq_iff_eq] at h; obtain h|h := h <;> rw [h] <;> decide)
  have definitions (r : NameWalk.Rs) := filter_nonPath r (·.1 == 0x6ffffffc)
    (by intro a h; rw [beq_iff_eq.mp h]; decide)
  simpa only [worldMap,keys,keyed,importKeys,importKey,roots,List.map_map,Function.comp_def,extract,imports,definitions] using congrArg (worldMap extract) h

private theorem imagesM {xs : List α} {ys : List β} (left : α → κ) (right : β → κ)
    (seen : ys.map right = xs.map left) (f : α → Except String γ) (g : β → Except String γ)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, right y = left x → g y = f x) :
    ys.mapM g = xs.mapM f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at seen
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at seen
      simp only [List.mapM_cons,agree x (by simp) y (by simp) seen.1,
        ih seen.2 (fun a ha b hb eq => agree a (by simp [ha]) b (by simp [hb]) eq)]

def qualifiedRole (v : View) (src : ByteArray) (ws : Words) (slot : PoolRecords.Slot) (r : PathNameRole) :
    Except String (PLift (∀ t : PathNameRole, keyed id t = keyed (fun p => (slot.pool ⟨p⟩).bytes) r →
      role (emit src ws) v t = role src v r)) := do
  let ⟨base,_⟩ ← marked (dynamicValue r.rows 0x6ffffffe "duplicate" "missing")
  let ⟨root⟩ ← Soname.demand (Root r base) "requires one original version root"
  let ⟨es,read⟩ ← marked (readDemandChain v src r.layers ⟨r.pool⟩ base)
  let ⟨bounds⟩ ← Soname.demand (slot.start ≤ slot.stop ∧ slot.stop < r.pool.size ∧ slot.text.size ≤ slot.stop-slot.start) "unavailable original slot"
  let ⟨references⟩ ← Soname.demand (slot.namesOK (image v src r base) es = true) "overwrites version name"
  let ⟨physical⟩ ← Soname.demand (recordsOK v src ws r base es = true) "overwrites version records"
  return ⟨fun t eq => by
    simp only [keyed,Prod.mk.injEq] at eq
    obtain ⟨_,layers,_,_,rows,pool⟩ := eq
    have rootsEq := congrArg (fun (rs : NameWalk.Rs) => rs.filter (·.1 == 0x6ffffffe)) rows
    have ver (rs : NameWalk.Rs) := filter_nonPath rs (·.1 == 0x6ffffffe)
      (by intro a h; rw [beq_iff_eq.mp h]; decide)
    simp only [ver] at rootsEq
    have emitted := slot.role_emit v src ws r t base es root rootsEq layers pool read bounds references physical
    have original : demandRows v src r.layers r.rows r.pool = .ok es := by unfold demandRows; rw [root]; exact read
    rw [emitted]
    simp [role,original,bind,Except.bind,pure,Except.pure]⟩

def versionAtRangeOn (src text : ByteArray) (s : PathNameSource) (ws : Words) (area : Span) (ix len : Nat) :
    let slot := PoolRecords.Slot.mk ix (ix+len) text
    Except String (PLift (∀ t, t.view = s.view → keys id t = keys (fun p => (slot.pool ⟨p⟩).bytes) s →
      atSource (emit src ws) t = atSource src s)) := do
  let slot := PoolRecords.Slot.mk ix (ix+len) text
  let ⟨sec⟩ ← sectionsForPlan src text s.view ws area ix len
  let ⟨each⟩ ← allFacts (qualifiedRole s.view src ws slot) (s.worlds.flatMap Prod.snd)
  return ⟨by
    intro t view all
    let observed := fun (bytes : ByteArray) (w : Nat × List PathNameRole) => do
      let names ← w.2.mapM (role bytes s.view)
      pure (w.1,names)
    let kS := fun (w : Nat × List PathNameRole) => (w.1,w.2.map (keyed (fun p => (slot.pool ⟨p⟩).bytes)))
    let kT := fun (w : Nat × List PathNameRole) => (w.1,w.2.map (keyed id))
    have worlds : t.worlds.mapM (observed (emit src ws)) = s.worlds.mapM (observed src) := by
      apply imagesM kS kT all
      intro w hw z hz eq
      obtain ⟨page,roles⟩ := Prod.mk.inj eq
      have sightings : z.2.mapM (role (emit src ws) s.view) = w.2.mapM (role src s.view) := by
        apply imagesM (keyed (fun p => (slot.pool ⟨p⟩).bytes)) (keyed id) roles
        intro r hr new _ same
        exact each r (List.mem_flatMap.mpr ⟨w,hw,hr⟩) new same
      dsimp only [observed]
      rw [page,sightings]
    unfold atSource
    rw [view,sec]
    change (do let a ← sections src s.view; let b ← t.worlds.mapM (observed (emit src ws)); pure (a,b)) =
      (do let a ← sections src s.view; let b ← s.worlds.mapM (observed src); pure (a,b))
    rw [worlds]⟩
end VersionSupport.Fitting
#print axioms VersionSupport.Fitting.versionAtRangeOn
