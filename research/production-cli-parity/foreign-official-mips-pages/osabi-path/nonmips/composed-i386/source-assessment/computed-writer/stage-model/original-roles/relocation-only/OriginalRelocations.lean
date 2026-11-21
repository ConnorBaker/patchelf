import StageModel
open Patchelf Elf ClassView StoredNeeded I386Image
namespace PoolAppend
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for Format, RelocationTable

private theorem sourceRelocations (src : ByteArray) (p : Model) (s : Sample p (rows:=rows))
    (same : relocationViews src View.i386ProgramRoles DirectRelocations.sample =
      relocationViews p.src View.i386ProgramRoles DirectRelocations.sample)
    (grew : p.src.size < p.out.size) : retainRuntimeRelocations src p.out=.ok () := by
  have first := s.retained
  have ne : (p.src==p.out)=false := by apply Bool.eq_false_iff.mpr; intro eq; have h := congrArg ByteArray.size (eq_of_beq eq); omega
  unfold retainRuntimeRelocations at first ⊢
  rw [ne] at first
  simp only [Bool.false_eq_true,if_false] at first
  by_cases h : (src==p.out)=true
  · simp [h,pure,Except.pure]
  · simp only [if_neg h]
    unfold DirectRelocations.sample at same
    rw [same]; exact first

def Prepared.originalRelocations (src : ByteArray) (o : Source staged text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) :
    Except String (PLift (retainRuntimeRelocations src (q.stage.model o).out=.ok ())) := do
  let p := q.stage.model o
  have sz := placed_size p.src p.ws s.frame.install
  have more := q.stage.positive
  have grew : p.src.size<p.out.size := by change staged.size<_; rw [sz]; exact Nat.lt_add_of_pos_right more
  if h : src=staged then
    return ⟨by simpa only [h] using s.retained⟩
  else
    let ⟨x,old⟩ ← getRead (relocationViews src View.i386ProgramRoles DirectRelocations.sample)
    let ⟨y,mid⟩ ← getRead (relocationViews staged View.i386ProgramRoles DirectRelocations.sample)
    let ⟨same⟩ ← demand (x=y) "OS ABI changes relocation sample"
    pure <| PLift.up (sourceRelocations src p s (old.trans ((congrArg Except.ok same).trans mid.symm)) grew)
end PoolAppend
#print axioms PoolAppend.Prepared.originalRelocations
