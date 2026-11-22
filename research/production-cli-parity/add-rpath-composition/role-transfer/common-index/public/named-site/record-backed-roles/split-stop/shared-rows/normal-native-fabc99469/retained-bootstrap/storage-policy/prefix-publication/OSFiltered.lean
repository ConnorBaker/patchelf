module
public import OSPathFrame
import all OSPathFrame
import all Patchelf.Elf.StoredNeeded
@[expose] public section
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded
private theorem filter_loop (src : ByteArray) (ps : List Segment) (a : Payloads) :
    forIn ps a (step src)=forIn (ps.filter osPayload) a (step src) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    by_cases live : osPayload p=true
    · by_cases fit : p.file.within src.size=true <;>
        simp [live,List.forIn_cons,step,fit,bind,Except.bind,pure,Except.pure,ih]
    · simpa [List.filter_cons,live,List.forIn_cons,step,bind,Except.bind,pure,Except.pure] using ih a
theorem payloads_selected (before : view src=.ok v) (after : view (emit src ws)=.ok w)
    (same : v.segments.toList.filter osPayload = w.segments.toList.filter osPayload)
    (perm : Licensed src ws (payloadSpans v)) :
    ∃ a b, osPathPayloads src=.ok a ∧ osPathPayloads (emit src ws)=.ok b ∧ (a==b)=true := by
  rw [as_loop before,as_loop after,filter_loop src,filter_loop (emit src ws),←same]
  obtain ⟨a,b,l,r,h,_⟩ := loop_frame src (emit src ws) (v.segments.toList.filter osPayload) #[] #[]
    (emit_size ..).symm (by simp) (by simp) (fun p hp _ =>
      have mem : p.file ∈ payloadSpans v := List.mem_map.mpr ⟨p,hp,rfl⟩
      ⟨by simpa [Span.within] using (perm.2 _ mem).1,(emit_read perm mem).symm⟩)
  exact ⟨a,b,l,r,h⟩
end Patchelf.Elf.ClassView.StoredRunpath
