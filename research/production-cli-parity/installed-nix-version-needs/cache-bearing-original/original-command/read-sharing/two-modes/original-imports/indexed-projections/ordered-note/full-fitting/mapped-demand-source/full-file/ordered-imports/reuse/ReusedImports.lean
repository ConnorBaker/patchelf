import ImportReadBatch
import VersionEffects
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheRoles CacheVersions VersionSupport
open Patchelf.Research.Soname
namespace ReusedImports
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
abbrev Agree (a b : Except String α) := ∃ v, a=.ok v ∧ b=.ok v

/-- The demand list may truncate both input lists. A matching entry is consumed at each rank. -/
private theorem zip_agree (xs : List α) (ys : List β)
    (f : α × δ → Except String γ) (g : β × δ → Except String γ)
    (sz : xs.length = ys.length)
    (agree : ∀ x y, (x,y) ∈ xs.zip ys → ∀ d, Agree (f (x,d)) (g (y,d))) (ds : List δ) :
    Agree ((xs.zip ds).mapM f) ((ys.zip ds).mapM g) := by
  induction xs generalizing ys ds with
  | nil => cases ys <;> simp_all [Agree,pure,Except.pure]
  | cons x xs ih =>
    cases ys with
    | nil => simp at sz
    | cons y ys =>
      cases ds with
      | nil => exact ⟨[],by simp [pure,Except.pure],by simp [pure,Except.pure]⟩
      | cons d ds =>
        obtain ⟨a,ha,hb⟩ := agree x y (by simp) d
        obtain ⟨as,ta,tb⟩ := ih ys (by simpa using sz) (fun i j h => agree i j (by simp [h])) ds
        exact ⟨a::as,by simp [ha,ta];rfl,by simp [hb,tb];rfl⟩

structure Resources (src : ByteArray) (ws : Words) (s t : PathNameSource) : Prop where
  format : t.view.format=s.view.format
  worlds : s.worlds.length=t.worlds.length
  paired : ∀ w u, (w,u) ∈ s.worlds.zip t.worlds → w.1=u.1 ∧ w.2.length=u.2.length ∧
    ∀ r v, (r,v) ∈ w.2.zip u.2 → ∀ d, Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view v d)

theorem Resources.imports (h : Resources src ws s t) (d : Meaning) :
    Agree (importsAt src s d) (importsAt (emit src ws) t d) := by
  unfold importsAt
  apply zip_agree _ _ _ _ h.worlds
  intro w u mem arg
  obtain ⟨page,length,each⟩ := h.paired _ _ mem
  obtain ⟨a,old,new⟩ := zip_agree w.2 u.2
    (fun p => roleImports src s.view p.1 p.2) (fun p => roleImports (emit src ws) t.view p.1 p.2)
    length (fun r v hr ds => each r v hr ds) arg.2
  exact ⟨(w.1,a),congrArg (fun m : Except String _ => do return (w.1,←m)) old,
    by rw [page];exact congrArg (fun m : Except String _ => do return (u.1,←m)) new⟩

theorem Resources.check (h : Resources src ws s t)
    (a : atSource src s=.ok ds) (b : atSource (emit src ws) t=.ok ds) :
    check src s (emit src ws) t=.ok () := by
  obtain ⟨imports,old,new⟩ := h.imports ds
  unfold PathVersionNeeds.check
  split
  · rfl
  · simp [compareReadings,a,b,old,new,need,bind,Except.bind,pure,Except.pure]
def symbolWorlds (s : PathNameSource) := s.worlds.map fun (n,rs) => (n,rs.map PathNameRole.symbols)

theorem symbols_of_meaning {s t : PathNameSource} (h : MappedPathSet.normalize t.meaning=MappedPathSet.setMeaning s.meaning text force) :
    symbolWorlds s=symbolWorlds t := congrArg (fun m => m.symbols.2) h.symm

private theorem paired_keys {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (eqn : xs.map f=ys.map g) {a b} (hit : (a,b) ∈ xs.zip ys) : f a=g b := by
  induction xs generalizing ys with
  | nil => simp at hit
  | cons x xs ih =>
    cases ys with
    | nil => simp at hit
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      rcases List.mem_cons.mp hit with same | rest
      · cases same; exact head
      · exact ih tail rest


def collectRole (src : ByteArray) (ws : Words) (s t : PathNameSource) (r u : PathNameRole)
    (fmt : t.view.format=s.view.format) (names : u.symbols=r.symbols)
    (license : ∀ z, Except String (PLift (physical src ws z))) :
    Except String (PLift (∀ d, Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view u d))) := do
  let ⟨shape⟩ ← demand (u.uses=r.uses ∧ roots u=roots r ∧ defRoots u=defRoots r)
    "changed import uses or coordinates"
  let ⟨origin⟩ ← demand (defRoots r=#[] ∧ OriginNames r=true) "local definitions or missing original names"
  let ⟨kept⟩ ← keepImports src ws s.view t.view r u fmt names shape.1 shape.2.1 shape.2.2
    (importReadBatch src ws s.view t.view r u license)
  return ⟨fun d => by
    obtain ⟨value,old⟩ := kept.2 origin.1 origin.2 d
    exact ⟨value,old,(kept.1 d).trans old⟩⟩
def source (src : ByteArray) (ws : Words) (s t : PathNameSource) (keys : symbolWorlds s=symbolWorlds t) :
    Except String (PLift (Resources src ws s t)) := do
  let ⟨fmt⟩ ← demand (t.view.format.wide=s.view.format.wide ∧ t.view.format.msb=s.view.format.msb) "changed format"
  have sameFormat : t.view.format=s.view.format := by cases h : t.view.format; cases j : s.view.format; simp_all
  let license ← licensedCell src ws
  let worlds := s.worlds.zip t.worlds
  let ⟨paired⟩ ← allFacts (P := fun (q : {x // x ∈ worlds}) =>
    q.val.1.1=q.val.2.1 ∧ q.val.1.2.length=q.val.2.2.length ∧
    ∀ r v, (r,v) ∈ q.val.1.2.zip q.val.2.2 → ∀ d, Agree (roleImports src s.view r d) (roleImports (emit src ws) t.view v d)) (fun ⟨(w,u),hw⟩ => do
      have ⟨page,rows⟩ := Prod.mk.inj (paired_keys keys hw)
      let pairs := w.2.zip u.2
      let ⟨roles⟩ ← allFacts (P := fun q : {x // x ∈ pairs} => ∀ d, Agree (roleImports src s.view q.val.1 d) (roleImports (emit src ws) t.view q.val.2 d))
        (fun ⟨(r,v),h⟩ => collectRole src ws s t r v sameFormat (paired_keys rows h).symm license) pairs.attach
      return ⟨page,by simpa using congrArg List.length rows,fun r v h => roles ⟨(r,v),h⟩ (by simp)⟩) worlds.attach
  return ⟨sameFormat,
    by simpa only [symbolWorlds,List.length_map] using congrArg List.length keys,
    fun w u h => paired ⟨(w,u),h⟩ (by simp)⟩
end ReusedImports
#print axioms ReusedImports.source
