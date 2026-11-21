import FitAdmit
import CacheProjection
import MappedTableCapture
import MappedElection
import ProjectChangedFile
open Patchelf.Elf ClassView StoredNeeded CacheProtected VersionWord.Joint ClassView.NeededRoleRows
namespace MixedStorage
deriving instance DecidableEq for ClassView.Section, Segment, View
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem bound {a : Except String α} {k : α → Except String β} (h : a >>= k = .ok z) :
    ∃ x, a = .ok x ∧ k x = .ok z := by cases a <;> simp_all [bind,Except.bind]
private theorem sourceBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem first_mapped {v : View} (h : v.stringRoles b = .ok xs)
    (hl : v.i386Pages b = some ls) (orig : v.i386ProgramRoles b ls = .ok (o::os))
    (read : v.mappedRefs b ls o = .ok refs) : xs[1]? = some refs := by
  unfold View.stringRoles at h
  obtain ⟨linked,_,h⟩ := bound h
  simp only [hl,orig,List.mapM_cons,read,sourceBind] at h
  obtain ⟨rest,inner,h⟩ := bound h
  obtain ⟨tail,_,eq⟩ := bound inner
  cases eq
  cases h
  rfl


def unchangedRole (src text : ByteArray) (a : FittedInput) : Except String (PLift (
    (a.v.stringRoles (rewritePathRange src a.window.pos (a.window.pos+a.old.size) text)).toOption !=
      some (a.roles.map (setPathRefs a.tag (some text))))) := do
  let v := a.v
  let ⟨chosen,hv⟩ ← record (view src)
  let ⟨f,fmt⟩ ← record (identify src)
  let ⟨os,oh⟩ ← record (pure (v.i386Pages src) : Except String _)
  let some ls := os | throw "missing mapped pages"
  let ⟨origins,ho⟩ ← record (v.i386ProgramRoles src ls)
  let o::rest := origins | throw "no original mapped role"
  let ⟨ss,frame⟩ ← MappedTableFrame.capture v src ls o
  let ⟨refs,rr⟩ ← record (v.mappedRefs src ls o)
  let ⟨same⟩ ← needProof (chosen = v ∧ f = v.format) "different fitted view"
  let support := MappedElection.support src v
  let ⟨h⟩ ← needProof (RewriteRoom src text support a.window.pos a.old.size ∧
    RewriteRoom src text ss a.window.pos a.old.size ∧
    (a.roles.map (setPathRefs a.tag (some text)))[1]? != some refs) "fitted write can change mapped path"
  let dst := rewritePathRange src a.window.pos (a.window.pos+a.old.size) text
  let ws : Words := [(⟨0,src.size⟩,dst)]
  have license {rs} (r : RewriteRoom src text rs a.window.pos a.old.size) : Licensed src ws rs :=
    (rewriteFrame r).asLicensed (fun z hz => (r.2.2 z hz).1)
  have eq : emit src ws = dst := emitWhole (rewriteFrame h.1).size
  return ⟨by
    obtain ⟨_,pages,orig⟩ := MappedElection.selectors src ws v (same.2 ▸ fmt) (same.1 ▸ hv) (license h.1)
    rw [eq] at pages orig
    have target : v.mappedRefs dst ls o = .ok refs := by
      unfold View.mappedRefs at rr ⊢
      have retained := MappedTableFrame.same frame (license h.2.1)
      rw [eq] at retained
      rw [retained]; exact rr
    change (v.stringRoles dst).toOption != some _ 
    cases res : v.stringRoles dst with
    | error e => rfl
    | ok xs =>
      apply bne_iff_ne.mpr
      intro equal
      have e : xs = a.roles.map (setPathRefs a.tag (some text)) := Option.some.inj equal
      have wrong := first_mapped res (pages.trans (Except.ok.inj oh)) ((orig ls).trans ho) target
      exact (bne_iff_ne.mp h.2.2) (e ▸ wrong)⟩
end MixedStorage
