import CommonRoles
import WatchedWithdraw

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.UniformNotes

structure Shape (v : View) (size : Nat) (p : Row) where
  areas : List RuntimeNoteArea
  uniform : Geometry v size p areas
  allAreas : runtimeNoteAreas v size p = .ok areas
  ordered : numbered v.segments.size areas = true
  hasFirst : ∃ w ws o os, uniform.worlds = w :: ws ∧ w.2.2 = o :: os

def shape (v : View) (size : Nat) (p : Row) : Except String (Shape v size p) := do
  let ⟨as,allAreas⟩ ← marked (runtimeNoteAreas v size p)
  let uniform ← geometry v size p as
  let ⟨ordered⟩ ← FreshPath.demand (numbered v.segments.size as = true) "unavailable or repeated NOTE segment index"
  match e : uniform.worlds with
  | [] => throw "no first NOTE world"
  | w::ws => match k : w.2.2 with
    | [] => throw "no first NOTE role"
    | o::os => return ⟨as,uniform,allAreas,ordered,⟨w,ws,o,os,e,k⟩⟩

private def adapted (h : Shape v size p) (eqn : ∀ i ∈ List.range v.segments.size, r i = p i) :
    Shape v size r := by
  let g := h.uniform
  have ww := NoteSelectors.worlds_eq v r p .both eqn
  have aa := NoteSelectors.areas_eq v size r p
  have full : runtimeNoteAreas v size r = runtimeNoteAreas v size p := by
    unfold runtimeNoteAreas checkedPages
    rw [ww]
    simp only [aa _ eqn]
  exact ⟨h.areas,⟨g.worlds,ww.trans g.elected,g.canonical,g.bound,
    fun w hw => (aa _ eqn).trans (g.areasAt w hw)⟩,full.trans h.allAreas,h.ordered,h.hasFirst⟩

private theorem summary (s : Shape v src.size (raw v src v.pht.pos)) (seen : view src = .ok v)
    (pass : roleNotes src = .ok obs) :
    (some <$> retainedNotes src) = .ok ((firstRole obs).map (List.filterMap keptRow)) := by
  obtain ⟨w,ws,o,os,hw,ho⟩ := s.hasFirst
  exact from_roles seen s.uniform hw ho s.allAreas s.ordered pass

private theorem trimmed (xs : RetainedNotes) :
    (CacheOmit.dropCache xs).filterMap keptRow = xs.filterMap keptRow := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    let trim := fun (r : List NoteMeaning) => r.filter (fun (k,n,_) => !(k == nixCacheNoteType.toNat && n == nixCacheOwner))
    have idem : trim (trim r) = trim r := by simp [trim,List.filter_filter,Bool.and_self]
    have ds : CacheOmit.dropCache (r::rs) =
        (if !(trim r).isEmpty then trim r :: CacheOmit.dropCache rs else CacheOmit.dropCache rs) := by
      unfold CacheOmit.dropCache
      rw [List.map_cons,List.filter_cons]
    have kr : keptRow r = (if (trim r).isEmpty then none else some (trim r)) := rfl
    have kt : keptRow (trim r) = (if (trim r).isEmpty then none else some (trim r)) := by
      change (if (trim (trim r)).isEmpty then none else some (trim (trim r))) = _
      rw [idem]
    cases e : (trim r).isEmpty <;> simp only [ds,e,kr,kt,Bool.not_false,Bool.not_true,
      if_true,if_false,Bool.false_eq_true,List.filterMap_cons,ih]


local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem roleGoal (old : RoleNotes) :
    (firstRole (CacheOmit.expectedRoles old)).map (List.filterMap keptRow) =
    (firstRole old).map (List.filterMap keptRow) := by
  cases old with
  | nil => rfl
  | cons w ws =>
    rcases w with ⟨pg,os⟩
    cases os with
    | nil => rfl
    | cons rs rest => exact congrArg some (trimmed rs)

theorem legacy (source : Shape v src.size (raw v src v.pht.pos)) (seen : view src = .ok v)
    (target : Shape u dst.size (raw u dst u.pht.pos)) (placed : view dst = .ok u)
    (old : roleNotes src = .ok obs) (new : roleNotes dst = .ok (CacheOmit.expectedRoles obs)) :
    ∃ prior, retainedNotes src = .ok prior ∧ checkRetainedNotes prior dst = .ok () := by
  have a := summary source seen old
  have b := summary target placed new
  rw [roleGoal] at b
  cases es : retainedNotes src with
  | error msg => simp [es,Functor.map,Except.map] at a
  | ok prior =>
    refine ⟨prior,rfl,?_⟩
    cases et : retainedNotes dst with
    | error msg => simp [et,Functor.map,Except.map] at b
    | ok final =>
      have eqn : final = prior := by simpa [et,es,Functor.map,Except.map] using b.trans a.symm
      subst final
      simp [checkRetainedNotes,et,bind,Except.bind,pure,Except.pure]

end Patchelf.Research.UniformNotes

namespace Patchelf.Research.UniformNotes
open FreshPath MappedWire Elf.Encoder
def checkFromRoles (src : ByteArray) (t : ElfFile) (h : PlacedHeader t)
    (old : roleNotes src = .ok obs) (new : roleNotes (encodeBody t) = .ok (CacheOmit.expectedRoles obs)) :
    Except String (PLift (∃ prior, retainedNotes src = .ok prior ∧ checkRetainedNotes prior (encodeBody t) = .ok ())) := do
  let ⟨v,seen⟩ ← marked (view src)
  let oldPlan ← shape v src.size (raw v src v.pht.pos)
  let numeric ← shape h.v (encodedFileSize t) (ph h.v (phtWire t))
  have num := adapted (r := raw h.v (encodeBody t) h.v.pht.pos) numeric
    (fun i hi => h.rows i (List.mem_range.mp hi))
  have outPlan : Shape h.v (encodeBody t).size (raw h.v (encodeBody t) h.v.pht.pos) := by
    rw [encodeBody_size_eq]
    exact num
  return ⟨legacy oldPlan seen outPlan h.seen old new⟩
end Patchelf.Research.UniformNotes

namespace Patchelf.Research.WatchedPublication
def roleCommon (src : ByteArray) (mode : Bool) (text : String) (q : Span) (keys : CacheWord.Keys)
    (b : UInt8) : Except String ((out : ByteArray) × PLift (
      let policy := if mode then "reclassify" else "withdraw"
      output src policy text q keys b = .ok out ∧
      (∀ dest, publish src policy text q keys b dest = IO.FS.writeBinFile dest out) ∧
      ∃ prior, retainedNotes src = .ok prior ∧ checkRetainedNotes prior out = .ok ())) := do
  let ⟨r,selected⟩ ← marked (withdraw src mode text q keys b)
  let model := r.2.2.2.path.placed
  let h ← FreshPath.placedHeader model
  let ⟨common⟩ ← UniformNotes.checkFromRoles src model h r.2.2.1.down.1 r.2.2.2.notes
  return ⟨encodeBody model,⟨(withdraw_read (dest := "") selected).1,
    fun dest => (withdraw_read (dest := dest) selected).2,common⟩⟩
#print axioms roleCommon
end Patchelf.Research.WatchedPublication
