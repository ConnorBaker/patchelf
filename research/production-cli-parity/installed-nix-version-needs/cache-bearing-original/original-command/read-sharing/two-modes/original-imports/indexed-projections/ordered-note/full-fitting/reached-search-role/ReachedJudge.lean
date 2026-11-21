import RefLaw
import SelectSchedules
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open Patchelf.Research Soname VerdefPath MappedPathSet CacheRoles
open Lean in
macro "reachedJudge" : term => return mkIdent ((Name.num `_private.SelectSchedules 0).str "CacheRoleMode" |>.str "judge")
open Lean in
macro "reduceJudge" : tactic => do
  let j := mkIdent ((Name.num `_private.SelectSchedules 0).str "CacheRoleMode" |>.str "judge")
  let g := mkIdent ((Name.num `_private.SearchRoleJudge 0).str "Patchelf" |>.str "Research" |>.str "SearchRole" |>.str "gate")
  `(tactic| simp only [$j:ident, demand, SearchRole.certify, $g:ident, dif_pos, true_and, * ,bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool])
namespace CacheRoleMode

/-- The cells come from the two ordered source assignments. Each interval includes its own NUL. -/
def LiveCells (old fresh text : ByteArray) (rows : RoleOutcome.Rows) : Prop :=
  ∀ r ∈ rows, pathStringTag r.1 = true →
    if pathTag r.1 = true then fresh.extract r.2 (r.2 + text.size + 1) = text.push 0
    else ∃ name, (StringTable.mk old).lookup r.2 = some name ∧ r.2 + name.size < fresh.size ∧
      ∀ j, r.2 ≤ j → j ≤ r.2 + name.size → fresh[j]? = old[j]?

theorem judge_source {force src text xs ys before after rows next}
    (plain : StringTable.findNullFrom text 0 0 = none) (nonempty : text.isEmpty = false)
    (shape : next = rows.map (SearchRole.retag force))
    (one : (rows.filter (fun r => pathTag r.1)).size = 1)
    (cells : LiveCells (window src xs before) (window src ys after) text rows)
    : ∃ x y, ∃ hx : pathRoleStrings (window src xs before) rows = .ok x,
      ∃ hy : pathRoleStrings (window src ys after) next = .ok y,
        (reachedJudge force text rows _ x next _ y hx hy).isOk = true := by
  subst next
  have rights (r) (mem : r ∈ rows) (sel : pathStringTag r.1 = true) := cells r mem sel
  have readable (r) (mem : r ∈ rows) (sel : pathStringTag r.1 = true) (no : pathTag r.1 = false) :
      ((StringTable.mk (window src xs before)).lookup r.2).isSome = true := by
    have h := rights r mem sel
    simp only [no,Bool.false_eq_true,if_false] at h
    obtain ⟨_,seen,_⟩ := h
    rw [seen]; rfl
  have expected (r) (mem : r ∈ rows) (sel : pathStringTag r.1 = true) :
      (StringTable.mk (window src ys after)).lookup r.2 =
        if pathTag r.1 then some text else (StringTable.mk (window src xs before)).lookup r.2 := by
    have h := rights r mem sel
    cases tag : pathTag r.1 <;> simp only [tag, Bool.false_eq_true, if_false, if_true] at h ⊢
    · obtain ⟨_,seen,bound,frame⟩ := h
      rw [seen]
      exact lookup_replay seen bound frame
    · simpa [plain] using StringTable.lookup_of_stored_bytes _ _ _ h
  have ok (i : Fin rows.size) := readable rows[i] (Array.getElem_mem i.isLt)
  have names (i : Fin rows.size) := expected rows[i] (Array.getElem_mem i.isLt)
  obtain ⟨x,y,hx,hy,_⟩ := SearchRole.selected force _ _ text rows one readable expected nonempty
  refine ⟨x,y,hx,hy,?_⟩
  reduceJudge
  rw [dif_pos ok]
  dsimp only
  rw [dif_pos names]

open PathPublication DirectRelocations
/-- The scalar inputs are the same original-byte projections used by qualifyFields. -/
def rowAt (f : Format) (src : ByteArray) (ws : Words) (s : Span) (i : Nat) :=
  let get := fun k =>
    let w := f.dynamic.locate k (s.pos+i*f.dynamic.size)
    f.read (planned src ws w) 0 w.len
  (get .tag, get .value)

theorem reached_fields (old : qualifyFields f src xs a n = .ok u)
    (fresh : qualifyFields f src ys b n = .ok z)
    (tagValues : ∀ i : Fin n, rowAt f src ys b i = SearchRole.retag force (rowAt f src xs a i))
    (one : ((Array.ofFn fun i : Fin n => rowAt f src xs a i).filter (fun r => pathTag r.1)).size=1)
    (cells : LiveCells (window src xs before) (window src ys after) text
      (Array.ofFn fun i : Fin n => rowAt f src xs a i))
    (plain : StringTable.findNullFrom text 0 0 = none) (nonempty : text.isEmpty=false) :
    ∃ x y, ∃ hx : pathRoleStrings (window src xs before) u.val = .ok x,
      ∃ hy : pathRoleStrings (window src ys after) z.val = .ok y,
        (reachedJudge force text u.val _ x z.val _ y hx hy).isOk = true := by
  have values {ws s v} (q : qualifyFields f src ws s n = .ok v) :
      v.val = Array.ofFn (fun i : Fin n => rowAt f src ws s i) := by
    simp only [qualifyFields,demand,bind,Except.bind,pure,Except.pure] at q
    repeat' first | split at q | contradiction | cases q
    rfl
  apply judge_source plain nonempty
  · rw [values old,values fresh]
    apply Array.ext
    · simp
    · intro i h k
      simpa only [Array.getElem_ofFn,Array.getElem_map] using tagValues ⟨i,by simpa using h⟩
  · simpa only [values old] using one
  · simpa only [values old] using cells
end CacheRoleMode
#print axioms CacheRoleMode.reached_fields
