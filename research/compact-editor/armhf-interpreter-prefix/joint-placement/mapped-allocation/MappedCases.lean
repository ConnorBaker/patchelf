import LastMapping
open Editor.Header Editor.Interpreter
private def readable (flags : Nat) := flags &&& 4 != 0
private def entry (off va len : Nat) : Entry := ⟨0,1,⟨off,len⟩,va,len,4,4,0⟩

-- Earlier overlapping pages lose. A later page with a different origin wins.
example : filePagesWith #[entry 12 4 4,entry 4 4 8] 4 readable 5 5 6 = true := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
example : filePagesWith #[entry 4 4 8,entry 12 4 4] 4 readable 5 5 6 = false := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
example : filePagesWith #[entry 4 4 8,entry 4 4 4] 4 readable 5 5 6 = true := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
example : filePagesWith #[entry 5 4 8] 4 readable 5 4 4 = false := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
-- The range [va/page,(va+len-1)/page+1) can contain a page at len=0.
example : filePagesWith #[] 4 readable 4 4 0 = true := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
example : filePagesWith #[] 4 readable 5 5 0 = false := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide
example : filePagesWith #[] 4 readable 0 0 0 = false := by unfold filePagesWith; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem checkLast {ps : Array Entry} {seg : Entry} (last : ps.back? = some seg)
    (page d len : Nat) (facts : 0 < page ∧ 0 < len ∧ seg.kind = 1 ∧ readable seg.info = true ∧
      d + len ≤ seg.file.len ∧ seg.file.len ≤ seg.extent ∧ seg.file.pos % page = seg.va % page) :
    filePagesWith ps page readable (seg.file.pos+d) (seg.va+d) len = true := by
  obtain ⟨pre,rfl⟩ := Array.back?_eq_some_iff.mp last
  obtain ⟨p,l,k,r,f,m,c⟩ := facts
  simpa using filePagesWith_insert pre #[] seg page d len readable p l k r f m c (by simp)

private def mappedRange (ps : Array Entry) (r : Entry) (page : Nat) :
    Option (PLift (filePagesWith ps page readable r.file.pos r.va r.file.len = true)) :=
  match last : ps.back? with
  | none => none
  | some seg =>
    let d := r.file.pos - seg.file.pos
    if h : r.file.pos = seg.file.pos+d ∧ r.va = seg.va+d ∧ 0 < page ∧ 0 < r.file.len ∧
        seg.kind = 1 ∧ readable seg.info = true ∧ d+r.file.len ≤ seg.file.len ∧
        seg.file.len ≤ seg.extent ∧ seg.file.pos%page = seg.va%page then
      some ⟨by rw [h.1,h.2.1]; exact checkLast last page d r.file.len h.2.2⟩
    else none

private def verify (original out : ByteArray) (selectors : List Nat) : Except String String := do
  let ((_,old),_) ← readDirectory original
  let ((table,ps),(_,ss)) ← readDirectory out
  let some seg := ps.back? | throw "no row"
  let pages := pageSizes.filter (compatible old)
  let mut results := []
  for tag in selectors do
    let (some region) := (if tag == 6 || tag == 3 then ps.find? (·.kind == tag)
                          else ss.find? fun s => s.kind == 3 && s.va > 0) | throw "missing region"
    let d := region.file.pos - seg.file.pos
    unless seg.file.stop ≤ out.size do throw "LOAD beyond EOF"
    for page in pages do
      unless (mappedRange ps region page).isSome do throw "source geometry"
      unless filePagesWith ps page readable region.file.pos region.va region.file.len do throw "reader"
    results := results ++ [(d,region.file.len)]
  let s ← site out
  let t ← rows out true
  let p ← firstInterp t
  unless (coherentLast s t p).isSome == selectors.contains 3 && coherent s t p do throw "path admission"
  return s!"last-path={(coherentLast s t p).isSome} actual-path={coherent s t p} size={out.size} table={table.pos} LOAD=({seg.file.pos},{seg.va},{seg.file.len}) ranges={results} original-pages={pages}"

def main (args : List String) : IO Unit := do
  let [original,emitted,mode] := args | throw (IO.userError "original emitted i386-interp|i386-combined|armhf-combined")
  let ranges ← match mode with
    | "i386-interp" => pure [6,3]
    | "i386-combined" => pure [6,3,0]
    | "armhf-combined" => pure [6,0]
    | _ => throw (IO.userError "unknown selection")
  IO.println (← IO.ofExcept (verify (← IO.FS.readBinFile original) (← IO.FS.readBinFile emitted) ranges))
