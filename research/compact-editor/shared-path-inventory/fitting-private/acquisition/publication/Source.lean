import Winner
open Editor Editor.Dynamic
open private Image Image.pool Image.ps Image.strtab Image.ss Image.dynamic Image.references Image.editReads Image.dynamicObjects
  image hasProgram pathRetirement Reference Reference.toOperand Operand Operand.role Operand.width Operand.index Role.isPath
  require assign place keepDynamicObjects readings from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Fit
private theorem att {a : Except String α} (h : a = .ok v) : witness a = .ok ⟨v,h⟩ := by cases h; rfl
private theorem okBind (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl
private theorem finishBind {a : Except String α} {f : α → Except String β} (h : (a >>= f) = .ok b) :
    ∃ x, f x = .ok b := by cases a <;> simp_all [bind,Except.bind]; exact ⟨_,h⟩
private theorem unmap {a : Except String α} {f : α → β} (h : f <$> a = .ok b) :
    ∃ x, a = .ok x ∧ f x = b := by cases a <;> simp_all [Functor.map,Except.map]

/-- Given the actual old-path storage obligation, unchanged preferred indices make every successful
    realization take just the translated retirement writes, on either modifier mode. -/
theorem winning {src : ByteArray} {path : ByteArray} {v : Image} {refs : List Reference} {rs}
    {retirement : Header.Writes} (keep : Bool) (page : Option Nat)
    (imageSrc : image src = .ok v) (references : Image.references v src = .ok refs)
    (reads : Image.editReads v src refs (setSearchPath false path) = .ok rs)
    (storage : pathRetirement v src rs.2 refs (setSearchPath false path) keep = .ok retirement)
    (clean : 0 ∉ path.data) :
    let pool := Header.emit (Image.pool v) retirement
    let out := Header.emit src (retirement.map fun (i,bytes) => ((Image.strtab v).file.pos+i,bytes))
    pool.size = (Image.pool v).size →
    (∀ r ∈ refs, Role.isPath (Operand.role (Reference.toOperand r)) = true →
      Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok path ∧
      Operand.index (Reference.toOperand r) < 256^Operand.width (Reference.toOperand r)) →
    ∀ result, edit src (setSearchPath false path) page keep = .ok result → result = out := by
  intro pool out fits fitsRows result success
  have assigned := assignSame pool (Header.format src) refs path keep clean fitsRows
  have placed (move : Bool) : place v src pool page (some rs) move = .ok [] := by
    simp [place,fits]; rfl
  simp only [pool] at assigned placed
  obtain ⟨val,hval,rfl⟩ := unmap success
  simp only [realize,att imageSrc,att references,att reads,att storage,assigned,placed,okBind,
    List.nil_append,List.append_nil] at hval
  repeat' first | obtain ⟨_,hval⟩ := finishBind hval | split at hval
  all_goals first | contradiction | cases hval; rfl
/-- Only original images, references, subscriptions and retirement writes are needed to predict
    the emitted file. No reparse, target path query, placement attempt or edit runs here. -/
def original (src path : ByteArray) (keep : Bool) (page : Option Nat := none) :
    Except String { out // ∀ result, edit src (setSearchPath false path) page keep = .ok result → result = out } := do
  let ⟨v,hv⟩ ← witness (image src)
  let ⟨refs,hr⟩ ← witness (Image.references v src)
  let ⟨rs,hs⟩ ← witness (Image.editReads v src refs (setSearchPath false path))
  let ⟨writes,hw⟩ ← witness (pathRetirement v src rs.2 refs (setSearchPath false path) keep)
  let pool := Header.emit (Image.pool v) writes
  if hc : 0 ∉ path.data then
    if hf : pool.size = (Image.pool v).size then
      if h : ∀ r ∈ refs, let op := Reference.toOperand r
          Role.isPath (Operand.role op) = true → Operand.role op = .dynamic 29 ∧
          (StringPool.lookup pool (Operand.index op)).toOption = some path ∧
          Operand.index op < 256^Operand.width op then
        return ⟨_,winning keep page hv hr hs hw hc hf (by
          intro r hr yes
          obtain ⟨role,hit,bound⟩ := h r hr yes
          refine ⟨role,?_,bound⟩
          cases e : StringPool.lookup pool (Operand.index (Reference.toOperand r)) <;> simp_all [Except.toOption])⟩
  throw "original path index does not fit"

end Fit
