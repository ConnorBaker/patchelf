import Fresh
open Editor Dynamic Header
open private Image Image.pool Image.strtab Image.ps Image.ss Image.metadata Image.load Image.placementReads
  nameIndex place prependBody image from Editor.Dynamic

namespace ExistingLoad

theorem needed_same_page (src name : ByteArray) (pg : Option Nat) (v : Image)
    (original : image src = .ok v) (clean : 0 ∉ name.data)
    (absent : ∀ i, StringPool.lookup (Image.pool v) i ≠ .ok name)
    (memory : MemorySupport) (spans : List Area) (readers : Image.placementReads v src = .ok (memory,spans))
    (space : Space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v)
      ((Image.pool v) ++ name.push 0).size)
    (agree : preserves src spans (assignments v src ((Image.pool v) ++ name.push 0))) :
    prependNames src 1 [name] pg = prependNames src 1 [name] none := by
  have places (p) := place_inside v src _ p memory spans (by simp) space readers agree
  have idx := new_index (Image.pool v) name clean absent
  have body : prependBody v src 1 [name] pg false = prependBody v src 1 [name] none false := by
    simp only [prependBody,List.mapM_cons,List.mapM_nil,StateT.run,StateT.bind,StateT.pure,bind,Except.bind,
      pure,Except.pure,idx,places]
  simp only [prependNames,prependChecked,witness_ok original,bind,Except.bind,body]

end ExistingLoad
