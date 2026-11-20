import Trace
import Origin
import Patchelf.Elf.ClassPathSlot

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

private theorem header_support (seen : (header size).run src = .ok (h,ss)) :
    ∃ f : Format, (⟨0,f.header.size⟩ : Span) ∈ ss := by
  unfold header at seen
  obtain ⟨_,_,_,tab,_,rfl⟩ := bind_read.mp seen
  unfold tables at tab
  obtain ⟨_,_,_,_,tail,rfl⟩ := bind_read.mp tab
  obtain ⟨f,_,_,_,next,rfl⟩ := bind_read.mp tail
  obtain ⟨_,_,_,bytes,_,rfl⟩ := bind_read.mp next
  obtain ⟨_,rfl⟩ := (by simpa [fetch] using bytes)
  exact ⟨f,by simp⟩

theorem set_arch_byte {src middle text : ByteArray} {j page i : Nat} {v : View} {ss : List Span}
    {keepOld : Bool} {r : Read} (s : Source v src text r ss i)
    (set : setClassPath src text false none page keepOld = .ok middle) (lt : j < 52) :
    middle[j]? = src[j]? := by
  let ws := PathIndex.words v.format [((makePlan src r ss).site,i)] ++ (makePlan src r ss).fixed
  have computed : setClassPath src text false none page keepOld = .ok (emit src ws) :=
    (setClassPath_stored (page:=page) (keepOld:=keepOld) s.viewSource s.preparation s.allocation).1
  have eq := Except.ok.inj (set.symm.trans computed)
  obtain ⟨f,mem⟩ := header_support s.headerSource
  have room : j < f.header.size := by
    rcases f with ⟨w,e⟩
    cases w <;> cases e <;> exact Nat.lt_of_lt_of_le lt (by decide)
  have license : Licensed src ws (makePlan src r ss).frame := s.allocation.2
  have supported : (⟨0,f.header.size⟩ : Span) ∈ (makePlan src r ss).frame := by simp [makePlan,Plan.frame,mem]
  have window : (emit src ws).extract 0 f.header.size = src.extract 0 f.header.size := by
    simpa only [Span.bytes,Nat.zero_add] using emit_read license supported
  exact (congrArg (fun bytes : ByteArray => bytes[j]?) eq).trans <|
    (original_prefix_byte (src:=emit src ws) room).symm.trans <|
    (congrArg (fun bytes : ByteArray => bytes[j]?) window).trans (original_prefix_byte (src:=src) room)
#print axioms set_arch_byte
end Patchelf.Elf.ClassView.StoredRunpath
