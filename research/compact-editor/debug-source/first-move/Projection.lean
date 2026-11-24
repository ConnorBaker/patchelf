import FirstDebug
open Editor Header Dynamic
open private image Image Image.dynamic Image.ps Image.ss Image.metadata Image.placementReads sourcePages finalWriteAccess programFor from Editor.Dynamic
namespace FirstNumeric
/-- Source-only projection for the default fresh placement, whose ordered program row
    follows all original LOADs. The predicted exact file and reading use the chosen source
    plan and original row ordinals; no metadata is read back from an emitted file. -/
def projected (src : ByteArray) : Except String ((out : ByteArray) × (a : Area) × (old : List WordRow) × PLift
    (wordsIn (format src) (a.bytes out) = .ok ((21,0)::old))) := do
  let v ← image src
  let d := Image.dynamic v
  let ps := Image.ps v
  let ss := Image.ss v
  let f := format src
  let body := d.file.bytes src
  let ⟨old,source⟩ ← witness (wordsIn f body)
  let payload := prefixBytes f [(21,0)] body
  let want := finalWriteAccess ps (sourcePages ps none) d.file.pos ⟨d.va,d.file.len⟩ true
  let (memory,seen) ← Image.placementReads v src
  let spans := seen ++ (ss.toList.filter (·.kind != 8)).map (·.file)
  let (pos,va,plan) ← freshPlace src payload ps ss (Image.metadata v) memory spans d.alignment none none want
  let some p ← programFor ps d | throw "no runtime table"
  let some first := ps[0]? | throw "no program directory"
  let some (_,offsetBytes) := plan.find? (fun w => w.1 == f.pick 28 32 && w.2.size == f.width) | throw "no PHT field"
  let off ← f.read offsetBytes 0 f.width
  let base := off+(p.base-first.base)
  let flags ← f.read src (d.base+8) f.width
  let sec := f.putWord d.base
  let ph := f.putWord base
  let fields := [ph (f.rowSize true) payload.size,ph f.memorySize payload.size,
    sec (f.rowSize false) payload.size,sec 8 flags,
    sec (f.rowOffset false) pos,sec (f.rowAddress false) va,
    ph (f.rowOffset true) pos,ph (f.rowAddress true) va,ph f.physical va,
    (base+f.programFlags,f.encode p.info 4)]
  let head := plan.dropLast
  let some (_,last) := plan.getLast? | throw "no appended payload"
  let gap := last.extract 0 (pos-src.size)
  let a := Area.mk (src.size+gap.size) payload.size
  let n := body.size / (2*f.width)
  if h : body.size = n*(2*f.width) ∧ plan = head++[(src.size,gap++payload)] ∧
      (head.all (fun w => decide (w.1+w.2.size ≤ src.size))) = true ∧
      (fields.all (fun w => decide (w.1+w.2.size ≤ a.pos ∨ a.stop ≤ w.1))) = true then
    have ⟨extent,affine,within,apart⟩ := h
    have saved := appendedWindow src gap payload head fields
      (fun w hw => of_decide_eq_true (List.all_eq_true.mp within w hw))
      (fun w hw => of_decide_eq_true (List.all_eq_true.mp apart w hw))
    have read := prependedBody f body n 21 0 old extent source (by decide)
      (Nat.lt_of_lt_of_le (by decide : 21 < 2^32) (word_bound f))
      (Nat.lt_of_lt_of_le (by decide : 0 < 2^32) (word_bound f))
    return ⟨emit (emit src plan) fields,a,old,⟨by rw [affine,saved]; exact read⟩⟩
  throw "source plan outside append projection"
end FirstNumeric
