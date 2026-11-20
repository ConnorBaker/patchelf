import ForceRoleJudge
import ProjectedSpellingPool
import NameFrame
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.MappedPathSet
namespace Patchelf.Research.ForceRole

/-- Source bytes or the first covering assignment must supply every character and its terminator. -/
def Spelling (src : ByteArray) (ws : Words) (pool : Span) (i : Nat) (value : ByteArray) : Prop :=
  i + value.size + 1 ≤ pool.len ∧ (StringTable.findNullFrom value 0 0).getD value = value ∧
  ∀ k : Fin (value.push 0).size,
    (assigned ws (pool.pos + (i + k.val))).getD (src[pool.pos + (i + k.val)]?.getD 0) = (value.push 0)[k]

theorem Spelling.lookup (h : Spelling src ws pool i value) :
    (StringTable.mk (poolCells src ws pool)).lookup i = some value := by
  obtain ⟨inside,clean,cells⟩ := h
  rw [←clean]
  apply StringTable.lookup_of_stored_bytes
  apply ByteArray.ext_getElem
  · have len : (poolCells src ws pool).size=pool.len := Array.size_ofFn
    rw [ByteArray.size_extract,len,Nat.min_eq_left inside,ByteArray.size_push]
    omega
  · intro k hk hv
    simpa [poolCells,ByteArray.getElem_extract,ByteArray.getElem_eq_getElem_data,
      Array.getElem_ofFn] using cells ⟨k,hv⟩

/-- Each original occurrence supplies its own obligations, including repeated and overlapping indices. -/
def ReferenceCells (src : ByteArray) (xs ys : Words) (pool : Span) (rows : Array (Nat × Nat)) (text : ByteArray) : Prop :=
  pool.pos + pool.len ≤ src.size ∧ ∀ r ∈ rows, pathStringTag r.1 = true →
    if pathTag r.1 then Spelling src ys pool r.2 text
    else ∃ value, Spelling src xs pool r.2 value ∧ Spelling src ys pool r.2 value

theorem ReferenceCells.effects (h : ReferenceCells src xs ys pool rows text) :
    Readable (poolCells src xs pool) rows ∧ Expected (poolCells src xs pool) (poolCells src ys pool) text rows := by
  constructor
  · intro r member registered retained
    have ref := h.2 r member registered
    rw [if_neg (by simp [retained])] at ref
    obtain ⟨b, before, _⟩ := ref
    simp [before.lookup]
  · intro r member registered
    have ref := h.2 r member registered
    cases tag : pathTag r.1 with
    | true => simpa [tag] using (show Spelling src ys pool r.2 text from by simpa [tag] using ref).lookup
    | false =>
      obtain ⟨b, before, after⟩ := (show ∃ b, Spelling src xs pool r.2 b ∧ Spelling src ys pool r.2 b from by simpa [tag] using ref)
      simp [before.lookup, after.lookup]
/-- Different nonzero numeric indices may denote the same spelling. A zero symbol index is its own case. -/
def SymbolRef (src : ByteArray) (xs ys : Words) (pool : Span) (i j : Nat) : Prop :=
  (i=0 ∧ j=0) ∨ (i≠0 ∧ j≠0 ∧ ∃ b, Spelling src xs pool i b ∧ Spelling src ys pool j b)

theorem SymbolRef.at (ref : SymbolRef src xs ys pool i j) :
    atName (poolCells src xs pool) i = atName (poolCells src ys pool) j := by
  rcases ref with ⟨rfl,rfl⟩ | ⟨hi,hj,b,old,fresh⟩
  · rfl
  · simp [atName,hi,hj,old.lookup,fresh.lookup,pure,Except.pure]

theorem symbolTable (f : Format) (a b : ByteArray)
    (count : a.size/f.symbol.size=b.size/f.symbol.size)
    (resources : ∀ k < b.size/f.symbol.size,
        SymbolRef src xs ys pool (f.field a f.symbol (k*f.symbol.size) .name)
          (f.field b f.symbol (k*f.symbol.size) .name)) :
    StoredRunpath.names f a (poolCells src xs pool) = StoredRunpath.names f b (poolCells src ys pool) :=
  names_values f a b _ _ count (fun k hk => (resources k hk).at)


theorem ReferenceCells.judge (h : ReferenceCells src xs ys pool rows text)
    (one : (rows.filter (fun r => pathTag r.1)).size=1)
    (nonempty : text.isEmpty=false) :
    (certify (poolCells src xs pool) (poolCells src ys pool) text rows).isOk=true := by
  obtain ⟨readable,expected⟩ := h.effects
  have old (i : Fin rows.size) := readable rows[i] (Array.getElem_mem i.isLt)
  have names (i : Fin rows.size) := expected rows[i] (Array.getElem_mem i.isLt)
  let ask (p : Prop) [Decidable p] (m : String) : Except String (PLift p) :=
    if h : p then .ok ⟨h⟩ else .error m
  obtain ⟨a,b,ha,hb,effect⟩ := forced _ _ _ rows one readable expected nonempty
  let done : PLift (∀ x y, pathRoleStrings (poolCells src xs pool) rows=.ok x →
      pathRoleStrings (poolCells src ys pool) (rows.map toRpath)=.ok y →
      RoleOutcome.left text true rows x=RoleOutcome.right (rows.map toRpath) y) :=
    ⟨by intro x y hx hy; cases Except.ok.inj (ha.symm.trans hx); cases Except.ok.inj (hb.symm.trans hy); exact effect⟩
  change ((do
    let _ ← ask _ "expected one original path"
    let _ ← ask _ "empty path request"
    let _ ← ask _ "unreadable retained original name"
    let _ ← ask _ "incorrect projected string reference"
    pure done) : Except String _).isOk=true
  simp [ask,one,nonempty,pure,Except.pure,bind,Except.bind,Except.isOk]
  rw [dif_pos (by exact old), dif_pos (by exact names)]
  rfl

end Patchelf.Research.ForceRole
#print axioms Patchelf.Research.ForceRole.ReferenceCells.judge
#print axioms Patchelf.Research.ForceRole.symbolTable
