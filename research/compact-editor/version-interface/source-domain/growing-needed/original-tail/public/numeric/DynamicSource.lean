import GrowthGeometry
import WheelStage
open Editor Header Dynamic FileReading
open private Row Row.mk Row.tag Row.value Row.operand Image Image.active Image.dynamic Image.dynamicOperands Image.pool Image.load
  Reference Reference.mk Reference.name Reference.toOperand Operand Operand.mk Operand.role Operand.offset Operand.index Operand.width
  locatedRows stringTag from Editor.Dynamic
open private role idx spelling from Resident
namespace Wheel

private def enrolled (t : Nat) := stringTag t || [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains t
private def updatedRow (pool old : ByteArray) (p n k : Nat) (r : Row) :=
  Row.mk (Row.tag r) (TailGrowth.proposal pool old p n k (Row.tag r,Row.value r)).2 (Row.operand r)

private theorem locatedMap (f : Format) (a : Area) (xs : List WordRow) (pool old : ByteArray) (p n k : Nat) :
    locatedRows f a (xs.map (TailGrowth.proposal pool old p n k)) =
      (locatedRows f a xs).map (updatedRow pool old p n k) := by
  simp only [locatedRows,List.zipIdx_map,List.map_map]
  rfl

private theorem zipMap {xs : List α} {ys : List β} {f : α → γ} {g : β → γ} (len : xs.length = ys.length)
    (point : ∀ z ∈ xs.zip ys, f z.1 = g z.2) : xs.map f = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp [point (x,y) (by simp),ih (by simpa using len) (fun z hz => point _ (by simp [hz]))]

private def sourceMatch (f : Format) (pool : ByteArray) (r : Row) (s : Reference) : Prop :=
  let t := Row.tag r
  t ≠ 5 ∧ t ≠ 10 ∧ t ≠ 14 ∧ Reference.toOperand s = Operand.mk (.dynamic t) (Row.operand r) f.width (Row.value r) ∧
    (StringPool.lookup pool (Row.value r)).toOption = some (Reference.name s)

private instance (f : Format) (pool : ByteArray) (r : Row) (s : Reference) : Decidable (sourceMatch f pool r s) := by
  unfold sourceMatch; infer_instance

private theorem oneWord (f : Format) (pool old new : ByteArray) (r : Row) (s : Reference) (last : Option Nat)
    (p n k : Nat) (different : new ≠ old) (matchSource : sourceMatch f pool r s) :
    let u := updatedRow pool old p n k r
    Operand.mk (if Row.tag u == 14 && some (Row.operand u) != last then .earlierSoname else .dynamic (Row.tag u))
      (Row.operand u) f.width (Row.value u) = Reference.toOperand (requested (replaceNeeded [(old,new)]) k s) := by
  rcases r with ⟨t,x,pos⟩
  rcases s with ⟨op,name⟩
  obtain ⟨not5,not10,not14,opEq,lookup⟩ := matchSource
  dsimp only at opEq lookup not5 not10 not14
  subst op
  by_cases needed : t = 1
  · subst t
    by_cases hit : name = old
    · subst name
      simp [updatedRow,TailGrowth.proposal,requested,replaceNeeded,role,spelling,lookup,different]
    · simp [updatedRow,TailGrowth.proposal,requested,replaceNeeded,role,spelling,lookup,hit]
  · simp [updatedRow,TailGrowth.proposal,requested,replaceNeeded,role,spelling,not5,not10,not14,needed]

/-- Retain the source row order and offsets, including dependency rows following RPATH. -/
def dynamicFromSource (src : ByteArray) (v fresh : Image) (ds : List Reference) (old new : ByteArray)
    (k n : Nat) (sourceRows : List WordRow)
    (shape : Image.active fresh = locatedRows (format src) (Image.dynamic v).file
      (sourceRows.dropLast.map (TailGrowth.proposal (Image.pool v) old (Image.load v).file.stop n (Image.pool v).size))) :
    Option (PLift (Image.dynamicOperands fresh (format src) =
      ds.map (fun r => Reference.toOperand (requested (replaceNeeded [(old,new)]) k r)))) := do
  let f := format src
  let rows := locatedRows f (Image.dynamic v).file sourceRows.dropLast
  let picked := rows.filter (enrolled ∘ Row.tag)
  let ⟨index,different,count,paired⟩ ← verified (k = (Image.pool v).size ∧ new ≠ old ∧ picked.length = ds.length ∧
    ∀ z ∈ picked.zip ds, sourceMatch f (Image.pool v) z.1 z.2)
  return ⟨by
    rw [←index,locatedMap] at shape
    unfold Image.dynamicOperands
    simp only [shape,List.filter_map,List.map_map]
    apply zipMap count
    intro z hz
    exact oneWord f _ _ _ _ _ _ _ _ _ different (paired z hz)⟩

end Wheel
