import CacheSource
import ProjectedCache
import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ResolutionCache.Phases
open ClassView StoredNeeded Projection
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def allAligned (rt : Option RuntimeCacheNote) (idx : Array (Option Nat)) (before after : Array (List NoteMeaning)) :=
  before.toList.zipIdx.all fun (values,i) =>
    rt.any (·.segment == i) || idx[i]?.any fun o =>
      (match o with | none => some [] | some j => after[j]?) == some values

theorem aligned_of_all (h : allAligned rt idx before after = true) : aligned rt idx before after := by
  intro pair member miss
  rcases pair with ⟨a,i⟩
  have p := List.all_eq_true.mp h _ member
  simp only [miss,Bool.false_or] at p
  cases hi : idx[i]? with
  | none => simp [hi] at p
  | some o =>
    exact ⟨o,rfl,eq_of_beq (by simpa [hi] using p)⟩

structure Ready (src : ByteArray) (e : ElfFile) where
  n : Nat
  rt : Option RuntimeCacheNote
  g : Geometry
  x : Bounded src
  old : View
  v : View
  before : Array (List NoteMeaning)
  after : Array (List NoteMeaning)
  owner : cacheOwner src e = .ok (some (n,rt))
  nonzero : n ≠ 0
  geometryRead : geometry src e n rt = .ok g
  words : assignments src e n g = .ok x
  enough : 64 ≤ src.size
  valid : Licensed src x.val []
  source : view src = .ok old
  beforeRead : old.noteMeanings src = .ok before
  model : table src x.val = .ok v
  groups : notes src x.val = .ok after
  count : after.size = g.phdrs.size
  clear : (after.any (fun rows => rows.any fun (kind,name,_) =>
    kind == nixCacheNoteType.toNat && name == nixCacheOwner)) = false
  agree : allAligned rt g.indices before after = true
  changed : before.size ≠ after.size
  active : runtime src x.val v = .ok []

theorem Ready.realize (a : Ready src e) :
    prepareEdit src e = .ok (emit src a.x.val,transport a.g.indices,some (.common (kept a.after))) ∧
    view (emit src a.x.val) = .ok a.v ∧ a.v.runtimeCacheNotes (emit src a.x.val) = .ok [] ∧
    a.v.noteMeanings (emit src a.x.val) = .ok a.after := by
  have er := erase src e a.owner a.nonzero a.geometryRead a.words a.enough a.valid a.source a.beforeRead
    a.model a.groups a.count a.clear (aligned_of_all a.agree)
  have observed := (view_eq a.enough a.valid).trans a.model
  have ns := (notes_eq a.enough a.valid).trans a.groups
  simp only [observed,bind,Except.bind] at ns
  have neq : emit src a.x.val ≠ src := by
    intro same
    have sameV : a.v=a.old := Except.ok.inj (observed.symm.trans ((congrArg view same).trans a.source))
    have eq : a.after=a.before := Except.ok.inj (ns.symm.trans (((congrArg (fun t : View => t.noteMeanings (emit src a.x.val)) sameV).trans (congrArg a.old.noteMeanings same)).trans a.beforeRead))
    exact a.changed (congrArg Array.size eq.symm)
  have rn : retainedNotes (emit src a.x.val) = .ok (kept a.after) := (retained a.enough a.valid).trans (by rw [a.groups]; rfl)
  refine ⟨?_,observed,(runtime_eq a.valid _).trans a.active,ns⟩
  simp [prepareEdit,er,neq,rn,pure,Except.pure,bind,Except.bind]

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.Ready.realize
