import Placed
namespace WindowFile
open Editor Header Interpreter

structure Offered (src path : ByteArray) (page : Option Nat) where
  s : Site
  ps : Table
  p : Entry
  r : Room
  ws : Writes
  after : Writes
  selected : Interpreter.site src = .ok s
  programs : Interpreter.rows src true = .ok ps
  first : firstInterp ps = .ok p
  width : s.entry.file.len ≠ path.size+1
  resources : room src path s ps p = .ok r
  plan : freshPlan src path s ps r p page = .ok (ws,after)
  reads : Interpreter.Reads (emit src (ws++after)) path

private theorem wrote (src raw : ByteArray) (i : Nat) (bound : i ≤ src.size) :
    (Area.mk i raw.size).bytes (raw.copySlice 0 src i raw.size) = raw := by
  have mid (pre post : ByteArray) :
      (pre ++ raw ++ post).extract pre.size (pre.size+raw.size) = raw := by
    rw [←ByteArray.size_append,ByteArray.extract_append_size_left]
    exact ByteArray.extract_append_eq_right rfl (by simp)
  have h : (src.extract 0 i).size = i := by simp [ByteArray.size_extract,Nat.min_eq_left bound]
  simpa only [Area.bytes,Area.stop,ByteArray.copySlice_eq_append,Nat.zero_add,ByteArray.extract_zero_size,h]
    using mid (src.extract 0 i) (src.extract (i+min raw.size (raw.data.size-0)) src.data.size)

def source (src path : ByteArray) (page : Option Nat) : Except String (Offered src path page) := do
  let ⟨s,hs⟩ ← captured (Interpreter.site src)
  let ⟨ps,ht⟩ ← captured (Interpreter.rows src true)
  let ⟨p,hp⟩ ← captured (firstInterp ps)
  let ⟨r,hr⟩ ← captured (room src path s ps p)
  let ⟨(ws,after),hw⟩ ← captured (freshPlan src path s ps r p page)
  let g ← roots src (ws++after)
  match h : (ws++after).reverse with
  | (i,v) :: earlier =>
    let shape := earlier.reverse.foldl put (original src)
    let raw := path.push 0
    if ok : decide (v=raw) && g.s.entry.file.pos == i && g.s.entry.file.len == raw.size &&
        i ≤ shape.len && s.entry.file.len != path.size+1 && 0 < path.size &&
        path.size+1 ≤ 4096 && !path.data.contains 0 then
      return (by
       simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',and_assoc] at ok
       obtain ⟨rv,pos,len,bound,diff,lo,hi,clean⟩ := ok
       have steps : ws++after = earlier.reverse ++ [(i,v)] := by simpa using congrArg List.reverse h
       have a : g.s.entry.file = ⟨i,raw.size⟩ := by
         change Area.mk g.s.entry.file.pos g.s.entry.file.len = _; rw [pos,len]
       have b : i ≤ (emit src earlier.reverse).size := by
         change i ≤ (earlier.reverse.foldl put (original src)).len at bound
         rw [fold_original] at bound; exact bound
       have field : g.s.entry.file.bytes (emit src (ws++after)) = raw := by
         rw [a,steps,rv]
         simpa only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil] using wrote _ raw i b
       exact ⟨s,ps,p,r,ws,after,hs,ht,hp,diff,hr,hw,
         reads_at g.selected g.programs g.first g.mapping field lo hi (by simpa using clean)⟩)
    throw "incorrect assigned interpreter field"
  | [] => throw "missing final interpreter operand"
end WindowFile
