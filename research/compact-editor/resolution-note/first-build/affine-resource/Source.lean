import Backing
namespace Joint
open Editor Header Dynamic
deriving instance DecidableEq for Format
deriving instance DecidableEq for Area
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Except
local instance (rs : List Area) : Decidable (unobserved rs) := by unfold unobserved; infer_instance
structure Placed (note : Bool) (src body : ByteArray) (ps ss : Array Entry) (metadata : List Area)
    (s : MemorySupport) (rs : List Area) : Prop where
  rowsAt : ps = programs
  formatAt : format src = f
  selected : freshPlace src body ps ss metadata s rs (if note then 4 else 1) none (if note then some 4 else none) =
    .ok (262144+rows note*56,262144+rows note*56,plan src body note)
  backing : (Area.mk (262144+rows note*56) body.size).bytes (emit src (plan src body note)) = body
  permitted : preserves src rs (plan src body note) = true
/-- Both clients enroll original storage and the same original PHT/VA/scalar permissions.
    The placement, actual payload backing and byte-precise write license are conclusions. -/
def sourcePlace (note : Bool) (src body : ByteArray) (ps ss : Array Entry) (md : List Area)
    (s : MemorySupport) (rs : List Area) : Option (PLift (Placed note src body ps ss md s rs)) :=
  if h : ps = programs ∧ format src = f ∧ 58 ≤ src.size ∧ src.size ≤ 196624 ∧ f.read src 16 2 = .ok 3 ∧
      unobserved rs ∧ clear s (rows note*56) ∧ 262144+(rows note*56+body.size) < f.limit ∧
      rs.all (fun a => a.stop ≤ src.size) ∧ preserves src rs [(32,f.encode 262144 8),(56,f.encode (rows note) 2)] then
    some ⟨by
      obtain ⟨rfl,fmt,head,extent,typ,bits,dests,room,inside,words⟩ := h
      exact ⟨rfl,fmt,chosen note src body ss md s rs fmt extent typ bits dests room,
        installed _ _ _ _ _ head (by omega),
        (oldPermissions _ _ rs [_,_] (fun a h => of_decide_eq_true (List.all_eq_true.mp inside a h))).trans words⟩⟩
  else none
end Joint
#print axioms Joint.sourcePlace
