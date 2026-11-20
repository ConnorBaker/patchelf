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

def decodeRoot (f : Format) (src : ByteArray) (r : NeedRoot) : Except String (List PathVersionNeeds.Demand) := do
  let some (kind,pool) := r.linked | throw "missing section VERNEED pool"
  need (r.area.within src.size && kind == 3 && pool.within src.size) "invalid section VERNEED extent or pool"
  need (r.count ≤ r.area.len/16) "section VERNEED count exceeds extent"
  let (words,_) ← (versions f r.area r.area.pos r.count).run src
  words.mapM (wordDemand f r.area ⟨pool.bytes src⟩ src)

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

private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl

theorem sections_roots (v : View) (src : ByteArray) :
    PathVersionNeeds.sections src v = (roots v (countAt v src)).mapM (decodeRoot v.format src) := by
  rw [roots,← roots_filter]
  simp only [PathVersionNeeds.sections,PathVersionNeeds.sectionsWith,Array.toList_filterMapM]
  congr 1
  funext p
  obtain ⟨sec,i⟩ := p
  by_cases h : sec.kind = 0x6ffffffe
  · cases hp : v.sections[sec.link]? with
    | none => simp [kernel,rootAt,h,hp,decodeRoot,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,throw] <;> rfl
    | some pool =>
      simp only [kernel,rootAt,h,beq_self_eq_true,↓reduceIte,hp,Option.map_some,decodeRoot,countAt,map_eq_pure_bind,bind_assoc,pure_bind]
      rfl
  · simp [kernel,rootAt,h,pure,Except.pure]

private def fact (P : Prop) [Decidable P] (msg : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error msg

def rootFrame (src : ByteArray) (ws : Words) (f : Format) (r : NeedRoot) :
    Except String (PLift (decodeRoot f (emit src ws) r = decodeRoot f src r)) := do
  match h : r.linked with
  | none => return ⟨by simp [decodeRoot,h]⟩
  | some (k,pool) =>
    let ⟨p⟩ ← fact (Licensed src ws [pool]) "cache compaction changes the linked version string pool"
    let ⟨(words,trace),walk⟩ ← marked ((versions f r.area r.area.pos r.count).run src)
    let ⟨safe⟩ ← fact (Licensed src ws trace) "cache compaction changes a version provider row"
    let ⟨refs⟩ ← allFacts (wordResource src ws f r.area · ⟨pool.bytes src⟩) words
    have fresh := (versions f r.area r.area.pos r.count).replay walk (fun _ hs => emit_read safe hs)
    have readers := mappedEq words (fun w member => word_eq (refs w member))
    return ⟨by
      simp only [decodeRoot,h,emit_size,walk,fresh,emit_read p (s:=pool) (by simp)]
      exact congrArg (fun (q : Except String (List PathVersionNeeds.Demand)) => do
        need (r.area.within src.size && k == 3 && pool.within src.size) "invalid section VERNEED extent or pool"
        need (r.count ≤ r.area.len/16) "section VERNEED count exceeds extent"
        q) readers⟩

/-- The ordinal of an erased note may precede, follow, or neighbor any version
    section or linked STRTAB. Only the ordered roots and original reads enter
    the qualification. The count uses the projected cell at its new ordinal. -/
def keepVersionSections (a : Ready src e) : Except String (PLift
    (PathVersionNeeds.sections (emit src a.x.val) a.v = PathVersionNeeds.sections src a.old)) := do
  let f := a.old.format
  let ⟨eqF⟩ ← fact (a.v.format.wide=f.wide ∧ a.v.format.msb=f.msb) "format changed during cache removal"
  have format : a.v.format = f := by
    cases ha : a.v.format with | mk w b => cases hb : f; simpa only [ha,hb,Format.mk.injEq] using eqF
  let before := roots a.old (countAt a.old src)
  let atCount := fun i => field src a.x.val a.v.format a.v.format.sectionTable (a.v.shBase i) .info
  let ⟨same⟩ ← fact (roots a.v atCount = before) "cache compaction changes ordered version roots"
  let ⟨frames⟩ ← allFacts (rootFrame src a.x.val f) before
  have byIndex : countAt a.v (emit src a.x.val) = atCount :=
    funext fun i => field_eq a.valid a.v.format _ _ _
  return ⟨by
    rw [sections_roots,sections_roots,byIndex,same,format]
    exact mappedEq before (fun r m => frames r m)⟩

end CacheRoles
#print axioms CacheRoles.keepVersionSections
