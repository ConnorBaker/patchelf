import GrowthVersionWindow
open Patchelf.Elf ClassView StoredNeeded
open VersionSupport
namespace FixedOrigin.Version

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


end FixedOrigin.Version
