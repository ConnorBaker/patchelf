import Dispatch
import Production
import Scrub
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth.Outer

/-- All layout and retained-path rights are evaluated on the original buffer. -/
theorem publicFromOriginal (o : Origins) (s : Source o.v src text)
    (h : SourceLayout o src text s.refs page)
    (pre : preflight o.v src=.ok (area,reads)) (kept : covered area reads) :
    ∃ (finish : ByteArray → Except String ByteArray) (out : ByteArray),
      allocator src text page=finish out ∧
      setClassPath src text true none page false=mipsGrowthWith src text 15 (fun _ => finish out) ∧
      out.size=src.size+advance o.v src (o.area src text) (max 1 page) ∧
      (o.move src text).file.bytes out=o.pool.file.bytes src++text.push 0 := by
  obtain ⟨f,out,placed,reached,size,pool⟩ := publicPlacement src src text o page h.header (sourceClean pre kept) h
  exact ⟨f,out,placed,(dispatch s h.header).trans reached,size,pool⟩
end Patchelf.Research.Growth.Outer
#print axioms Patchelf.Research.Growth.Outer.publicFromOriginal
