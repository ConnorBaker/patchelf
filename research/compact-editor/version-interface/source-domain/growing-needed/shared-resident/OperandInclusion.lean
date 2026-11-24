import VersionInclusion
open Editor Header Dynamic Acquisition FileReading
open private Image Image.active Image.ss Image.dynamic Image.operandAbi Image.symbolOperands Image.operandTable Image.operands Image.pool Reference Reference.toOperand from Editor.Dynamic
open private emptyPool held headArea from NeededOperands
open private sharedBind from VersionInclusion
namespace Wheel

private theorem onBind (a : Option α) (b : Option β) (f : α → Option γ) (g : β → Option δ)
    (h : a.isSome → b.isSome) (k : ∀ x y, (f x).isSome → (g y).isSome) :
    (a >>= f).isSome → (b >>= g).isSome := by
  cases a <;> cases b <;> simp_all <;> apply k

theorem legacyOperands (src : ByteArray) (ws : Writes) (old fresh : Image) (n : Nat)
    (rs : List Reference) (req : Request) (rows : Image.active fresh = (Image.active old).map (PackageOperands.newNeeded n))
    (sections : Image.ss fresh = Image.ss old) (owner : Image.dynamic fresh = Image.dynamic old) :
    (PackageOperands.mapped src ws old fresh n rs req rows sections owner).isSome →
      (operands src ws fresh).isSome := by
  unfold PackageOperands.mapped operands
  dsimp only [bind,Option.bind]
  apply sharedBind
  rintro ⟨head,_,_⟩
  apply sharedBind
  rintro ⟨⟨⟩,_,_⟩
  have same := PackageOperands.symbolsQuery (old := emptyPool old)
      (fresh := emptyPool fresh) head (format head) sections owner
  apply onBind
  · intro hs
    change (held src ws (Image.symbolOperands (emptyPool fresh) head (format head))).isSome
    rw [same]
    exact hs
  intro syms syms'
  apply sharedBind
  intro runtime
  apply onBind
  · exact oldVersion src ws (emptyPool fresh) head n _ _ _
  intro needs newNeeds
  apply onBind
  · exact oldVersion src ws (emptyPool fresh) head n _ _ _
  intro defs newDefs _
  rfl
theorem sameOperands {src ws old fresh n rs req rows sections owner}
    (before : (PackageOperands.mapped src ws old fresh n rs req rows sections owner).isSome)
    (actual : Witness (Image.operands fresh (emit src ws))) :
    actual.val = (rs.map (Resident.rewrite (Image.pool fresh) req)).map Reference.toOperand := by
  obtain ⟨h,_⟩ := Option.isSome_iff_exists.mp before
  exact Except.ok.inj (actual.property.symm.trans h.down)

end Wheel
