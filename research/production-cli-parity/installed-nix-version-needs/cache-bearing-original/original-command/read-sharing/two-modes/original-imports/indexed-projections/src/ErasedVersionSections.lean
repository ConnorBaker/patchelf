import Certify
import OwnedErase
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
open VersionSupport ResolutionCache.Projection
namespace CacheRoles

local instance : DecidableEq Span := fun ⟨x,y⟩ ⟨u,v⟩ => if h : x=u ∧ y=v then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl) else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)

structure NeedRoot where
  area : Span
  linked : Option (Nat × Span)
  count : Nat
  deriving DecidableEq

def rootAt (v : View) (count : Nat → Nat) (p : ClassView.Section × Nat) : Option NeedRoot :=
  if p.1.kind == 0x6ffffffe then
    some ⟨p.1.file, (v.sections[p.1.link]?).map (fun s => (s.kind,s.file)),count p.2⟩
  else none

def roots (v : View) (count : Nat → Nat) :=
  v.sections.zipIdx.toList.filterMap (rootAt v count)

abbrev Project (α : Type) := Span → Nat → ByteArray → (Nat × List (Nat × Auxiliary)) → α
abbrev demandProjection : Project PathVersionNeeds.Demand := fun _ _ provider req =>
  PathVersionNeeds.demand provider (unindexed req)

def projectWord (project : Project α) (f : Format) (src : ByteArray) (area pool w : Span) :
    Except String α := do
  let st := StringTable.mk (pool.bytes src)
  let i := f.read src w.pos w.len
  let some name := st.lookup i | throw "invalid section VERNEED provider"
  let (req,_) ← (requirementAt f area ⟨true,w,st,st⟩).run src
  return project pool i name req

def decodeWith (project : Project α) (f : Format) (src : ByteArray) (r : NeedRoot) : Except String (List α) := do
  let some (kind,pool) := r.linked | throw "missing section VERNEED pool"
  need (r.area.within src.size && kind == 3 && pool.within src.size) "invalid section VERNEED extent or pool"
  need (r.count ≤ r.area.len/16) "section VERNEED count exceeds extent"
  let (words,_) ← (versions f r.area r.area.pos r.count).run src
  words.mapM (projectWord project f src r.area pool)

def countAt (v : View) (src : ByteArray) (i : Nat) :=
  v.format.field src v.format.sectionTable (v.shBase i) .info

def kernel (g : α → Option γ) (f : γ → Except String β) (a : α) : Except String (Option β) :=
  match g a with
  | none => .ok none
  | some v => some <$> f v

theorem roots_filter (xs : List α) (g : α → Option γ) (f : γ → Except String β) :
    xs.filterMapM (kernel g f) = (xs.filterMap g).mapM f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hit : g a with
    | none => simp [kernel,hit,List.filterMapM_cons,ih,bind,Except.bind]
    | some v =>
      cases h : f v with
      | error e => simp [kernel,hit,h,List.filterMapM_cons,bind,Except.bind,Functor.map,Except.map]
      | ok b => simp [kernel,hit,h,List.filterMapM_cons,ih]

theorem sectionsWith_roots (project : Project α) (v : View) (src : ByteArray) :
    PathVersionNeeds.sectionsWith project src v = (roots v (countAt v src)).mapM (decodeWith project v.format src) := by
  rw [roots,← roots_filter]
  simp only [PathVersionNeeds.sectionsWith,Array.toList_filterMapM]
  congr 1
  funext p
  obtain ⟨sec,i⟩ := p
  by_cases h : sec.kind = 0x6ffffffe
  · cases hp : v.sections[sec.link]? with
    | none => simp [kernel,rootAt,h,hp,decodeWith,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,throw] <;> rfl
    | some pool =>
      simp only [kernel,rootAt,h,beq_self_eq_true,↓reduceIte,hp,Option.map_some,decodeWith,countAt,map_eq_pure_bind,bind_assoc,pure_bind]
      rfl
  · simp [kernel,rootAt,h,pure,Except.pure]

def requireFact (P : Prop) [Decidable P] (msg : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

/-- Qualification errors are distinct from a shared reader result, which may itself be an error. -/
abbrev Common (x y : Except String α) := { r : Except String α // x = r ∧ y = r }

private theorem collected {f g : α → Except String β}
    (one : ∀ a, Except String (Common (f a) (g a))) (xs : List α) {rs}
    (h : xs.mapM (fun x => (one x).map Subtype.val) = .ok rs) :
    xs.mapM f = rs.mapM id ∧ xs.mapM g = rs.mapM id := by
  induction xs generalizing rs with
  | nil => cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases hx : one x with
    | error e => simp [List.mapM_cons,hx,Except.map,bind,Except.bind] at h
    | ok q =>
      cases ht : xs.mapM (fun a => (one a).map Subtype.val) with
      | error e => simp only [Except.map] at ht; simp [List.mapM_cons,hx,Except.map,ht,bind,Except.bind] at h
      | ok t =>
        simp only [Except.map] at ht; simp [List.mapM_cons,hx,Except.map,ht,bind,Except.bind] at h
        cases h
        exact ⟨by simp only [List.mapM_cons,q.property.1,(ih ht).1,id_eq],
          by simp only [List.mapM_cons,q.property.2,(ih ht).2,id_eq]⟩

def collectCommon {f g : α → Except String β} (one : ∀ a, Except String (Common (f a) (g a)))
    (xs : List α) : Except String (Common (xs.mapM f) (xs.mapM g)) := do
  let ⟨rs,h⟩ ← marked (xs.mapM fun x => (one x).map Subtype.val)
  return ⟨rs.mapM id,collected one xs h⟩

abbrev WordPlan (project : Project α) (src : ByteArray) (ws : Words) (f : Format) (area pool : Span) :=
  (w : Span) → Except String (Common (projectWord project f src area pool w)
    (projectWord project f (emit src ws) area pool w))

def rootResult (project : Project α) (src : ByteArray) (ws : Words) (f : Format)
    (prepare : ∀ area pool, Except String (WordPlan project src ws f area pool)) (chainError : String)
    (r : NeedRoot) : Except String (Common (decodeWith project f src r) (decodeWith project f (emit src ws) r)) := do
  match h : r.linked with
  | none => return ⟨.error "missing section VERNEED pool",by simp [decodeWith,h]; rfl,by simp [decodeWith,h]; rfl⟩
  | some (k,pool) =>
    let one ← prepare r.area pool
    let ⟨(words,trace),walk⟩ ← marked ((versions f r.area r.area.pos r.count).run src)
    let ⟨safe⟩ ← requireFact (Licensed src ws trace) chainError
    let ⟨values,old,new⟩ ← collectCommon one words
    have fresh := (versions f r.area r.area.pos r.count).replay walk (fun _ hs => emit_read safe hs)
    let checked := fun q : Except String (List α) => do
      need (r.area.within src.size && k == 3 && pool.within src.size) "invalid section VERNEED extent or pool"
      need (r.count ≤ r.area.len/16) "section VERNEED count exceeds extent"
      q
    return ⟨checked values,by simp only [decodeWith,h,walk]; exact congrArg checked old,
      by simp only [decodeWith,h,emit_size,fresh]; exact congrArg checked new⟩

def poolPlan (project : Project α) (src : ByteArray) (ws : Words) (f : Format)
    (area pool : Span) : Except String (WordPlan project src ws f area pool) := do
  let ⟨p⟩ ← requireFact (Licensed src ws [pool]) "cache compaction changes the linked version string pool"
  let st := StringTable.mk (pool.bytes src)
  return fun w => do
    let ⟨word⟩ ← requireFact (Licensed src ws [w]) "unlicensed original version read"
    let ⟨(req,trace),read⟩ ← marked ((requirementAt f area ⟨true,w,st,st⟩).run src)
    let ⟨aux⟩ ← requireFact (Licensed src ws trace) "unlicensed original version read"
    let i := f.read src w.pos w.len
    let value := match st.lookup i with
      | none => .error "invalid section VERNEED provider"
      | some name => .ok (project pool i name req)
    have rep := (requirementAt f area ⟨true,w,st,st⟩).replay read (fun _ hs => emit_read aux hs)
    return ⟨value,by
      dsimp only [st] at read
      cases h : (StringTable.mk (pool.bytes src)).lookup (f.read src w.pos w.len) <;> simp only [projectWord,value,st,i,h,read] <;> rfl,
      by
        unfold projectWord; rw [emit_read p (s:=pool) (by simp),VersionSupport.scalar word f]
        dsimp only [st] at rep
        cases h : (StringTable.mk (pool.bytes src)).lookup (f.read src w.pos w.len) <;> simp only [value,st,i,h,rep] <;> rfl⟩

/-- Compare ordered section occurrences using the original fields and a write schedule. -/
def pairedSections (project : Project α) (src : ByteArray) (ws : Words) (old new : View)
    (valid : Licensed src ws []) (prepare : ∀ a p, Except String (WordPlan project src ws old.format a p))
    (formatError rootsError chainError : String) : Except String (Common
      (PathVersionNeeds.sectionsWith project src old) (PathVersionNeeds.sectionsWith project (emit src ws) new)) := do
  let ⟨eqF⟩ ← requireFact (new.format.wide=old.format.wide ∧ new.format.msb=old.format.msb) formatError
  have fmt : new.format = old.format := by
    cases h : new.format; cases g : old.format; simpa only [h,g,Format.mk.injEq] using eqF
  let before := roots old (countAt old src)
  let atCount := fun i => field src ws new.format new.format.sectionTable (new.shBase i) .info
  let ⟨eqRoot⟩ ← requireFact (roots new atCount = before) rootsError
  let ⟨values,left,right⟩ ← collectCommon (rootResult project src ws old.format prepare chainError) before
  have counts : countAt new (emit src ws) = atCount := funext fun i => field_eq valid new.format _ _ _
  return ⟨values,by rw [sectionsWith_roots]; exact left,
    by rw [sectionsWith_roots,counts,eqRoot,fmt]; exact right⟩

def keepVersionSections (a : Ready src e) : Except String (PLift
    (PathVersionNeeds.sections (emit src a.x.val) a.v = PathVersionNeeds.sections src a.old)) := do
  let ⟨_,old,new⟩ ← pairedSections demandProjection src a.x.val a.old a.v a.valid (poolPlan _ _ _ _)
    "format changed during cache removal" "cache compaction changes ordered version roots"
    "cache compaction changes a version provider row"
  return ⟨new.trans old.symm⟩

end CacheRoles
#print axioms CacheRoles.keepVersionSections
