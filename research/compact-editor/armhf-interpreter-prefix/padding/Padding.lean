import Placed
namespace WindowFile
open Editor Header Interpreter

private theorem wrote (src raw : ByteArray) (i : Nat) (bound : i+raw.size ≤ src.size) :
    (Area.mk i raw.size).bytes (raw.copySlice 0 src i raw.size) = raw := by
  obtain ⟨pre,old,post,start,_,rfl,output⟩ := splitWrite src raw i bound
  rw [←output]
  simp only [Area.bytes,Area.stop,←start,←ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

private theorem extent (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    apply Nat.le_trans _ (ih _)
    simp [ByteArray.copySlice_eq_append]; omega

/-- Determine the new field from its last original assignment and restore the
    ordinary branch selection. The retained witness includes the executable plan. -/
structure Padded (src path : ByteArray) where
  writes : Writes
  chosen : set src path = .ok (emit src writes)
  reads : Interpreter.Reads (emit src writes) path

def fromPadding (src path : ByteArray) : Except String (Padded src path) := do
  let ⟨s,hs⟩ ← captured (Interpreter.site src)
  let ⟨ps,hps⟩ ← captured (Interpreter.rows src true)
  let ⟨p,hp⟩ ← captured (firstInterp ps)
  let ⟨r,hr⟩ ← captured (room src path s ps p)
  let ⟨ws,hw⟩ ← captured (padded src path s ps p r)
  let g ← roots src ws
  let a := g.s.entry.file
  let raw := path.push 0
  match h : ws.reverse with
  | (i,v) :: before =>
    if ok : decide (v = raw) && a.pos == i && a.len == raw.size && i+raw.size ≤ src.size &&
        s.entry.file.len != path.size+1 && 0 < path.size && path.size+1 ≤ 4096 && !path.data.contains 0 then
      return (by
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',and_assoc] at ok
        rcases ok with ⟨vEq,pos,len,bound,different,positive,limit,noNul⟩
        have sched : ws = before.reverse ++ [(i,v)] := by simpa using congrArg List.reverse h
        have data : g.s.entry.file.bytes (emit src ws) = raw := by
          change a.bytes (emit src ws) = raw
          have aEq : a = ⟨i,raw.size⟩ := by change Area.mk a.pos a.len = _; rw [pos,len]
          rw [aEq,sched,vEq]
          simpa only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil] using
            wrote (emit src before.reverse) raw i (Nat.le_trans bound (extent src _))
        have obs := reads_at g.selected g.programs g.first g.mapping data positive limit (by simpa using noNul)
        exact ⟨ws,(chosen_padding hs hps hp different hr hw obs).2,obs⟩)
    else throw "unlicensed padded interpreter field"
  | [] => throw "no assigned interpreter field"

end WindowFile
