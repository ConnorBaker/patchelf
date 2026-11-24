import Editor.StringPool
import Editor.AreaQuery

open Editor Header Acquisition
namespace Coincident

/-- The numerical value at one four-byte field selects a NUL-terminated spelling. -/
def name (src : ByteArray) (site : Nat) (pool : Area) : Except String ByteArray := do
  let i ← (field (format src) site 4).run.run src
  StringPool.lookup (pool.bytes src) i

/-- Once both section and loader selections elect the same field and string bytes,
    their two demands are realizable exactly when one succeeds and the spellings agree. -/
theorem both {src p q dynamic static old new} (site : p = q)
    (owner : Area.bytes dynamic src = Area.bytes static src) :
    (name src p dynamic = .ok new ∧ name src q static = .ok old) ↔
      name src p dynamic = .ok new ∧ new = old := by
  subst q
  have same : name src p dynamic = name src p static := by simp only [name,owner]
  rw [← same]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,Except.ok.inj (a.symm.trans b)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,a⟩

end Coincident
