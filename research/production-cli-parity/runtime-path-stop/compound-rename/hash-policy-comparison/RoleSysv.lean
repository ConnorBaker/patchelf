import Patchelf.Elf.SymbolQuerySource
namespace Patchelf.Elf.ClassView
/-- Same ABI records, one newly named export, one shared SysV chain. -/
def realizeOne (role : SymbolQueryRole) (name : ByteArray) : SymbolQueryRole :=
  {role with names := #[none,some name], hash := .sysv ⟨2,1,(fun _ => 1),(fun _ => 0)⟩}
theorem realizeOne_indices (role : SymbolQueryRole) (eligible : role.eligible 1 = true)
    (name query : ByteArray) :
    (realizeOne role name).indices query = .ok (if name == query then [1] else []) := by
  have bytes (a b : ByteArray) : (a.data.toList == b.data.toList) = (a == b) := by
    cases a; cases b; exact Array.beq_toList _ _
  change (SymbolLookup.SysV.mk 2 1 (fun _ => 1) (fun _ => 0)).lookup
    (fun i => ((#[none,some name][i]?.bind id).getD .empty).data.toList)
    role.eligible query.data.toList = _
  simp [SymbolLookup.SysV.lookup, SymbolLookup.pointerWalk, eligible, bytes,
    Functor.map, Except.map]
theorem realizeOne_answers (role : SymbolQueryRole) (eligible : role.eligible 1 = true)
    (name query : ByteArray) :
    (realizeOne role name).answers query =
      .ok (if name == query then [role.refs[1]!] else []) := by
  unfold SymbolQueryRole.answers
  rw [realizeOne_indices role eligible]
  split <;> rfl

/-- Useful original-reader qualification. The emitted-role query result is
constructed, not a hypothesis about a future target check. -/
theorem source_useful (role : SymbolQueryRole) (old name : ByteArray)
    (eligible : role.eligible 1 = true) (original : role.indices old = .ok [1]) :
    role.answers old = .ok [role.refs[1]!] ∧
    ∀ query, (realizeOne role name).answers query =
      .ok (if name == query then [role.refs[1]!] else []) := by
  constructor
  · simp only [SymbolQueryRole.answers, original]; rfl
  · exact realizeOne_answers role eligible name
end Patchelf.Elf.ClassView
