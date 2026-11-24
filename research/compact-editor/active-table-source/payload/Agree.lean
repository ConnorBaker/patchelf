import Tail
open Editor Editor.Header Editor.Dynamic Comparison Bridge
private theorem advanceAssoc {x : Except ε α} {f : α → Except ε β} {k : β → Except ε γ} {g : α → Except ε γ} (h : ∀ a, f a >>= k = g a) :
    ((x >>= f) >>= k) = (x >>= g) := (bind_assoc ..).trans (advance h)
theorem agrees (src body : ByteArray) (ps ss : Array Entry) (md : List Area) (s : MemorySupport) (rs : List Area)
    (a : Nat) (page header : Option Nat) (w residue : Bool) :
    freshPlace src body ps ss md s rs a page header w residue = previous src body ps ss md s rs a page header w residue := by
  cases hf : (ps.toList.filter (·.kind == 1)).head? <;> cases hr : ps[0]? <;>
    simp only [freshPlace, freshLayout, previous, hf, hr, refuse] <;> try rfl
  rename_i first row
  apply advanceAssoc
  intro _
  cases hp : pageSizes.reverse.find? (compatible ps) <;> simp only [bind_assoc, refuse] <;> try rfl
  rename_i pageBytes
  repeat' (apply advance; intro _)
  apply Bridge.tail src body ps ss md s first ⟨row.base,ps.size * (format src).stride true⟩ first.va pageBytes
    _ _ _ _ _ _ _ _ _ _ w (ps.toList.filter (·.kind == 6)) header
#print axioms agrees

theorem sameChooser : @freshPlace = @previous := by
  funext src body ps ss md s rs a page header w residue
  exact agrees src body ps ss md s rs a page header w residue
#print axioms sameChooser
