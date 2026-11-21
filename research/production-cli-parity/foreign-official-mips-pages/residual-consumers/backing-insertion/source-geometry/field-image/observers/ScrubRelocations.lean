import ScrubRights
import Prior
import Relocations
import ProgramBacking
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
open DirectRelocations
def ReadRight (a : Span) (reads : List Span) (q : Span) :=
  ∀ j : Fin q.len, untouched a reads (q.pos+j)
theorem scrubRelocations (v : View) (src : ByteArray) (r : Rows)
    (pre : preflight v src=.ok (a,reads))
    (fields : ∀ i : Fin v.segments.size, ∀ k, ReadRight a reads (v.format.program.locate k (v.phBase i)))
    (records : ∀ q∈supports v src r, q.pos+q.len≤src.size ∧ ReadRight a reads q) :
    ∃ clean, mipsPathSource v src false=.ok clean ∧
      v.observeRelocationRows src none r sample=v.observeRelocationRows clean none r sample := by
  obtain ⟨clean,actual,size,same⟩ := scrubRights pre
  refine ⟨clean,actual,observe_eq v src clean r r sample (fun _ _ => rfl) ?_⟩
  have ph (i : Nat) (hi : i<v.segments.size) :
      v.format.field clean v.format.program (v.phBase i)=v.format.field src v.format.program (v.phBase i) := by
    funext k
    apply read_frame
    intro j hj
    exact same _ (fields ⟨i,hi⟩ k ⟨j,hj⟩)
  intro va n selected
  have back := SonameAllocation.planned_backing v clean src.size _ size ph va n
  change v.backing clean va n=v.backing src va n at back
  unfold View.runtimeBytes View.runtimeOrigin
  simp only [back]
  cases origin : v.backing src va n with
  | error _ => rfl
  | ok q =>
    obtain ⟨key,hkey,addr,len,nz⟩ := selected
    have member : q∈supports v src r := List.mem_filterMap.mpr ⟨key,hkey,by simp [addr,len,nz,origin,Except.toOption,guard]⟩
    obtain ⟨fit,allowed⟩ := records q member
    apply congrArg Except.ok
    apply (ByteArray.extract_eq_extract_iff_getElem fit (size ▸ fit)).mpr
    intro j hj
    have obs := same _ (allowed ⟨j,hj⟩)
    rw [getElem?_pos clean _ (by omega),getElem?_pos src _ (by omega)] at obs
    exact (Option.some.inj obs).symm
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.scrubRelocations
