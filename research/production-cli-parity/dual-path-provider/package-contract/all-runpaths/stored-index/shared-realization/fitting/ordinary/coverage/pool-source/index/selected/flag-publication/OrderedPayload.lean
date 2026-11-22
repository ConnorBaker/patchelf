module
public import OSPathFrame
import all OSPathFrame
@[expose] public section
open Patchelf Elf ClassView StoredRunpath
namespace Moved.Publication

def record (p : Segment) := (p.kind,p.file.pos,p.file.len)
private def segment (r : Nat × Nat × Nat) : Segment := ⟨r.1,⟨r.2.1,r.2.2⟩,0,0⟩
def selectors (ps : List Segment) := (ps.filter osPayload).map record

private theorem projected (src : ByteArray) (ps : List Segment) (a : Payloads) :
    forIn ps a (step src) = forIn ((selectors ps).map segment) a (step src) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    by_cases sel : osPayload p = true
    · simp only [selectors,List.filter_cons,sel,ite_true,List.map_cons,List.forIn_cons]
      change _ >>= _ = step src p a >>= _
      congr 1
      funext next
      cases next with
      | done => rfl
      | yield a => exact ih a
    · simpa [selectors,List.filter_cons,sel,List.forIn_cons,step,bind,Except.bind,pure,Except.pure] using ih a

theorem aligned {src out : ByteArray} (h : view src=.ok v) (dst : view out=.ok w)
    (same : selectors v.segments.toList=selectors w.segments.toList) (size : src.size=out.size)
    (kept : ∀ p ∈ v.segments.toList.filter osPayload, p.file.within src.size=true ∧ p.file.bytes src=p.file.bytes out) :
    ∃ a b, osPathPayloads src=.ok a ∧ osPathPayloads out=.ok b ∧ (a == b)=true := by
  have frame : ∀ p ∈ (selectors v.segments.toList).map segment,
      osPayload p=true → p.file.within src.size=true ∧ p.file.bytes src=p.file.bytes out := by
    intro p hp _
    obtain ⟨_,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact kept q hq
  obtain ⟨a,b,ha,hb,ab,_⟩ := loop_frame src out _ #[] #[] size (by simp) (by simp) frame
  exact ⟨a,b,(as_loop h).trans ((projected ..).trans ha),(as_loop dst).trans
    ((projected ..).trans (same ▸ hb)),ab⟩
end Moved.Publication
