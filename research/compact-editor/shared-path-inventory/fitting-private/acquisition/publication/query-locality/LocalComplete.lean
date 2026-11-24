import Complete
import Local
open Editor Editor.Header Editor.Dynamic Fit.Local
open private Image Image.pool Image.ps Image.strtab Image.operands Image.references Image.editReads
  Image.dynamicObjects Operand Operand.width Operand.role Reference Role.isPath hasProgram image
  pathRetirement geometryQuery Image.objectValues from Editor.Dynamic
namespace Fit
private theorem inside (lead part tail : ByteArray) :
    (Area.mk lead.size part.size).bytes (lead++part++tail) = part := by
  simp only [Area.bytes,Area.stop,←ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

theorem completeFrom {src : ByteArray} {v g : Image} {ops : List Operand} {rs : List Reference} {support}
    (pre old path post lead trail : ByteArray) (free : Nat) (pg : Option Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (prior : Image.pool v = pre ++ old.push 0 ++ post)
    (source : src = (lead++pre)++old.push 0++(post++trail))
    (area : (Image.strtab v).file = ⟨lead.size,(pre++old.push 0++post).size⟩)
    (view : v = inFile g src) (dir : readDirectory src = .ok tables)
    (geom : (geometryQuery tables).run.run src = .ok g)
    (objects : (Image.objectValues g).run.run src = .ok obs) (program : hasProgram (Image.ps v) = true) (cache : cacheMarker src = false)
    (numeric : Image.operands v src = .ok ops) (original : Image.references v src = .ok rs)
    (sourceReads : Image.editReads v src rs (setSearchPath false path) = .ok support)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (width : ∀ op ∈ ops, Role.isPath (Operand.role op) = true → pre.size < 256^Operand.width op) :
    let raw := StringPool.fillPath old path free
    let pos := (Image.strtab v).file.pos + pre.size
    let out := Header.emit src [(pos,raw)]
    pathRetirement v src support.2 rs (setSearchPath false path) false = .ok [(pre.size,raw)] →
    directoryFree src pos raw.size →
    permits (geometryQuery tables).run src [(pos,raw)] →
    permits (Image.objectValues g).run src [(pos,raw)] →
    Image.operands (inFile g out) out = .ok ops →
    edit src (setSearchPath false path) pg = .ok out ∧
    (pg = none → old ≠ path → 0 ∉ old.data → FileEffect src out path old) := by
  intro raw pos out retire freeDir safe touched transport
  have origin : pos = (lead++pre).size := by simp only [pos,area,ByteArray.size_append]
  have bound : pos + raw.size ≤ src.size := by simp only [origin,source,ByteArray.size_append,raw,StringPool.fillPath_size,ByteArray.size_push]; omega
  obtain ⟨a,b,c,d⟩ := geometryObjects src raw pos bound freeDir tables dir geom safe touched objects
  rw [← view] at a c
  have samePos : (Image.strtab (inFile g out)).file.pos = (Image.strtab v).file.pos := by subst v; rfl
  have belongs : (Image.strtab g).file = ⟨lead.size,(pre++old.push 0++post).size⟩ := by subst v; exact area
  have pool : Image.pool (inFile g out) = pre++raw++post := by
    have wr : out = (lead++pre)++raw++(post++trail) := by
      rw [show out = emit src [(pos,raw)] from rfl,origin,source]
      exact StringPool.fillPath_copy (lead++pre) old path (post++trail) free
    change (Image.strtab g).file.bytes out = _
    rw [wr,belongs,show (pre++old.push 0++post).size = (pre++raw++post).size by simp [raw]]
    simpa only [ByteArray.append_assoc] using inside lead (pre++raw++post) trail
  exact complete pre old path post free pg fits clean prior a program cache numeric original sourceReads
    covered width retire (by omega) b samePos pool transport ⟨_,c,d⟩
end Fit
