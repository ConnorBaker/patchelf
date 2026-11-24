import Finish
import Roster
open Editor Editor.Dynamic
open private Reference Reference.name Reference.mk Reference.toOperand Operand Operand.mk Operand.role Operand.offset Operand.width Operand.index
  Image Image.pool Image.operands Image.references readings from Editor.Dynamic
open private atIndex stored from Editor.StringPool
open private refsIn refsCons from Roster
open private role idx spelling from Resident
namespace Resident

private theorem lookupStored {pool n : ByteArray} {i k : Nat} (hit : firstStored pool i n = some k) :
    StringPool.lookup pool k = .ok n := by
  unfold firstStored at hit
  cases e : atIndex pool n i <|> stored pool n with
  | none => simp [e] at hit
  | some x =>
    obtain rfl : x.val = k := by simpa [e] using hit
    exact x.property

def rewrite (p : ByteArray) (req : Request) (r : Reference) : Reference :=
  let op := Reference.toOperand r
  let n := (req (role r,spelling r)).2
  let k := if n = spelling r then idx r else winner p req r
  Reference.mk (Operand.mk (role r) (Operand.offset op) (Operand.width op) k) n

private theorem decode (rs : List Reference) (p : ByteArray)
    (each : ∀ r ∈ rs, StringPool.lookup p (idx r) = .ok (spelling r)) :
    refsIn p (rs.map Reference.toOperand) = .ok rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r with | mk op n =>
      simp only [List.map_cons,refsCons,ih (fun t ht => each t (List.mem_cons_of_mem _ ht))]
      have head := each _ List.mem_cons_self
      change StringPool.lookup p (Operand.index op) = .ok n at head
      rw [head]; rfl

theorem projected {v : Image} {b p rs req} (pool : Image.pool v = p)
    (numeric : Image.operands v b = .ok ((rs.map (rewrite p req)).map Reference.toOperand))
    (old : ∀ r ∈ rs, StringPool.lookup p (idx r) = .ok (spelling r))
    (roles : ∀ r ∈ rs, (req (role r,spelling r)).1 = role r)
    (changed : ∀ r ∈ rs, let n := (req (role r,spelling r)).2
      n ≠ spelling r → firstStored p (idx r) n = some (winner p req r)) :
    Image.references v b = .ok (rs.map (rewrite p req)) ∧ readings (rs.map (rewrite p req)) = (readings rs).map req := by
  constructor
  · change (do refsIn (Image.pool v) (← Image.operands v b)) = _
    simp only [numeric,pool,bind,Except.bind]
    apply decode
    intro ref mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    by_cases eq : (req (role r,spelling r)).2 = spelling r
    · simp only [role,spelling] at eq
      simpa only [rewrite,role,idx,spelling,eq,ite_true] using old r hr
    · have h := lookupStored (changed r hr eq)
      simp only [role,spelling] at eq
      simpa only [rewrite,role,idx,spelling,eq,ite_false] using h
  · simp only [readings,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact Prod.ext (roles r hr).symm rfl
end Resident
