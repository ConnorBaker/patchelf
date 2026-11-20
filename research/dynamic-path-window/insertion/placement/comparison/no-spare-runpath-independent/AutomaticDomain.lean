import RehomeChoice

namespace ElfDenotation.RehomeChoice.Review
/-- Exact detection by this executable. This does not characterize every
    possible witness of the independently defined Qualification. -/
theorem automatic_iff :
    (set src text).isOk ↔ SymbolRunpathChoice.Useful src text ∨ ∃ q, qualify src text = .ok q := by
  refine ⟨fun ok => ?_, admitted⟩
  cases run : SymbolRunpathChoice.set src text with
  | ok x => exact Or.inl x.useful
  | error err =>
    cases got : qualify src text with
    | ok q => exact Or.inr ⟨q,rfl⟩
    | error e => simp [set,setWith,run,got,Except.map,Except.isOk,Except.toBool] at ok
end ElfDenotation.RehomeChoice.Review
