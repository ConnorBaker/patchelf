import Patchelf.Elf.StoredNeeded
open Patchelf Elf ClassView StoredNeeded
namespace CacheRights
abbrev Directory := View × (Nat → Slot → Nat) × (Nat → Slot → Nat)
abbrev readLoop (fmt : Format) (areas : List RuntimeNoteArea) : Q Unit := do
  for a in areas do
    let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
    guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
private theorem one (fmt : Format) (a : RuntimeNoteArea) (reader : Span → ByteArray)
    (h : cacheNotesIn fmt a (reader a.area)=.ok []) :
    ((do let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
         guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
         pure (ForInStep.yield ())) : Q (ForInStep Unit)).readWith reader = .ok (.yield (),[a.area]) := by
  simp [Bind.bind,thenQ,fetch,h,liftE,guardQ,need,give,Pure.pure,Except.bind,Except.pure]
private theorem loop (fmt : Format) (areas : List RuntimeNoteArea) (reader : Span → ByteArray)
    (good : ∀ a ∈ areas, cacheNotesIn fmt a (reader a.area)=.ok []) :
    (readLoop fmt areas).readWith reader=.ok ((),areas.map (·.area)) := by
  let step (a : RuntimeNoteArea) (_ : Unit) : Q (ForInStep Unit) := do
    let notes ← liftE (cacheNotesIn fmt a (← fetch a.area))
    guardQ notes.isEmpty "foreign dependency edit requires absence of a mapped NixOS resolution note"
    pure (.yield ())
  have walk : (forIn areas () step).readWith reader=.ok ((),areas.map (·.area)) := by
    induction areas with
    | nil => rfl
    | cons a rest ih =>
      have head : (step a ()).readWith reader=_ := one fmt a reader (good a (by simp))
      have tail := ih (fun b hb => good b (by simp [hb]))
      simp only [List.forIn_cons,Bind.bind,thenQ,head,Except.bind,tail,Pure.pure,Except.pure,List.map_cons]; rfl
  change ((forIn areas () step) >>= (fun _ => pure ())).readWith reader = _
  simp [Bind.bind,thenQ,walk,Pure.pure,give,Except.bind,Except.pure]
private theorem bindEq (q : Q α) (k : α → Q β) (r : Span → ByteArray)
    (one : q.readWith r = .ok (x,ws)) (two : (k x).readWith r = .ok (y,ts)) :
    (q >>= k).readWith r = .ok (y,ws++ts) := by
  simp [Bind.bind,thenQ,one,two,Except.bind,Pure.pure,Except.pure]
theorem success (d : Directory) (r : Span → ByteArray) (n : Nat)
    (table : (tables n).readWith r=.ok (d,ss)) (strings : d.1.sections[d.1.names]?=some ns)
    (kind : ns.kind=3)
    (noName : (d.1.sections.any fun sec => (StringTable.mk (r ns.file)).lookup sec.name == some ".note.nixos.ldcache".toUTF8)=false)
    (areas : runtimeNoteAreas d.1 n d.2.1=.ok xs)
    (notes : ∀ a∈xs, cacheNotesIn d.1.format a (r a.area)=.ok []) :
    (noRuntimeCache n).readWith r=.ok ((),ss ++ ns.file :: xs.map (·.area)) := by
  unfold noRuntimeCache
  apply bindEq _ _ _ table
  simp only [strings]
  have k : (guardQ (ns.kind == 3) "invalid section name table").readWith r=.ok ((),[]) := by rw [kind]; rfl
  apply bindEq _ _ _ k
  apply bindEq _ _ _ (show (fetch ns.file).readWith r=.ok (r ns.file,[ns.file]) from rfl)
  have empty : (guardQ (!(d.1.sections.any fun sec => (StringTable.mk (r ns.file)).lookup sec.name ==
    some ".note.nixos.ldcache".toUTF8)) "cached foreign replacement requires cache policy").readWith r=.ok ((),[]) := by rw [noName]; rfl
  apply bindEq _ _ _ empty
  apply bindEq _ _ _ (show (liftE (runtimeNoteAreas d.1 n d.2.1)).readWith r=.ok (xs,[]) from by rw [areas]; rfl)
  exact loop _ _ _ notes
end CacheRights
