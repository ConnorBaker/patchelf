import ElfTheory.Addition

namespace ElfTheory.Addition
open Editor Editor.Header

/-- A bounded original spelling supplies the same wire at *both* projected
    origins, before releasing the changing path's bytes there. -/
theorem retirement_source (p : TableReplacement.Plan src)
    (read : Indirect.spelling ((TableExtent.original p.original).bytes src) idx = some old)
    (a : Area) (atPool : a = TableExtent.original p.original ∨ a = p.copy) :
    (((p.fields.view src p.length).area a).extract idx (idx + (old.size+1))) = old.push 0 := by
  have origin : (p.fields.view src p.length).area a = (TableExtent.original p.original).bytes src := by
    rcases atPool with rfl | rfl
    · exact TableExtent.acquire_pool p.acquired
    · exact TableExtent.acquire_copy p.acquired
  rw [origin]
  cases h : StringPool.lookup ((TableExtent.original p.original).bytes src) idx with
  | error => simp [Indirect.spelling,h,Except.toOption] at read
  | ok n =>
    simp only [Indirect.spelling,h,Except.toOption,Option.some.injEq] at read
    exact read ▸ (StringPool.lookup_wire h).2

end ElfTheory.Addition
