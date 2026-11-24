import Roster
open Editor Editor.Dynamic
open private Reference Reference.mk Reference.name Reference.toOperand Operand Operand.mk Operand.role Operand.offset Operand.width Operand.index
  Role.isPath assign nameIndex require Image Image.pool Image.operands Image.references namesAt readings from Editor.Dynamic
open private atIndex from Editor.StringPool
open private role idx spelling from Resident
open private refsIn from Roster
set_option linter.unusedSimpArgs false
namespace Resident
private theorem chosen {pool name : ByteArray} {i k : Nat} (clean : 0 ∉ name.data)
    (h : firstStored pool i name = some k) :
    (nameIndex i name).run pool = .ok (k,pool) := by
  unfold firstStored at h
  cases hit : atIndex pool name i <|> StringPool.stored pool name with
  | none => simp [hit] at h
  | some x =>
    obtain rfl : x.val = k := by simpa [hit] using h
    simp [nameIndex,StateT.run,clean,StringPool.internAt,hit]

private theorem fixedFold {σ α β ε : Type} (s : σ) (xs : List α)
    (step : β → α → StateT σ (Except ε) β) (update : β → α → β)
    (same : ∀ x ∈ xs, ∀ acc, (step acc x).run s = .ok (update acc x,s)) (acc : β) :
    (xs.foldlM step acc).run s = .ok (xs.foldl update acc,s) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,List.foldl_cons]
    show (do let (acc,s') ← (step acc x).run s; (xs.foldlM step acc).run s') = _
    rw [same x List.mem_cons_self]
    exact ih (fun a ha => same a (List.mem_cons_of_mem _ ha)) _

/-- Resident requests keep this pool and produce only the elected encoded-word assignments. -/
theorem assignResident {f : Header.Format} {pool : ByteArray} {rs : List Reference} {request : Request}
    (winner : Reference → Nat) (keep : Bool)
    (plain : ∀ r ∈ rs, (request (role r,spelling r)).2 ≠ spelling r → keep = false ∨ role r = .dynamic 29)
    (roles : ∀ r ∈ rs, (request (role r,spelling r)).1 = role r)
    (changed : ∀ r ∈ rs, let n := (request (role r,spelling r)).2
      n ≠ spelling r → 0 ∉ n.data ∧ firstStored pool (idx r) n = some (winner r) ∧
        winner r < 256^(Operand.width (Reference.toOperand r))) :
    assign f pool rs request keep = .ok (pool, rs.foldl (writes f request winner) []) := by
  unfold assign
  generalize h : StateT.run (m := Except String) (σ := ByteArray) (α := Header.Writes) (List.foldlM _ _ rs) pool = result
  have loop : result = .ok (rs.foldl (writes f request winner) [],pool) := by
    rw [←h]
    apply fixedFold
    intro r hr acc
    have hr' := roles r hr
    have hc := changed r hr
    have reflRole : (role r != role r) = false := by
      cases role r <;> first | rfl | change (!( _ == (_ : Nat))) = false; simp
    by_cases hs : (request (role r,spelling r)).2 = spelling r
    · simp only [role,idx,spelling] at *
      simp [writes,role,idx,spelling,hr',reflRole,hs,StateT.run,StateT.pure]
      rfl
    · obtain ⟨clean,hit,bound⟩ := hc hs
      obtain ⟨dep,son⟩ : (keep && (role r == .dynamic 1 || role r == .versionFile)) = false ∧
          (keep && role r == .dynamic 14) = false := by
        rcases plain r hr hs with h|h
        · simp [h]
        · rw [h]; cases keep <;> decide
      have choice := chosen clean hit
      have hn := beq_eq_false_iff_ne.mpr hs
      simp only [role,idx,spelling] at *
      simp only [writes,role,idx,spelling,hr',reflRole,hn,Bool.false_eq_true,ite_false,Bool.false_and,
        Bool.not_false,Bool.true_eq,Bool.false_or,dep,son,ite_true]
      change (do let (k,st) ← (nameIndex _ _).run pool
                 let (_,st') ← (liftM (require (k < 256^_) _) : StateT ByteArray (Except String) Unit).run st
                 return ((if k == _ then acc else _),st')) = _
      rw [choice]
      simp [bind,Except.bind,StateT.run,require,bound]
      rfl
  rw [loop]
  rfl


theorem firstStored_of_read {pool : ByteArray} {i : Nat} {name : ByteArray}
    (h : StringPool.lookup pool i = .ok name) : firstStored pool i name = some i := by
  unfold firstStored atIndex
  split <;> rename_i eq <;> rw [h] at eq
  · cases eq; simp
  · contradiction
end Resident
namespace Fit
/-- A fitting edit with unchanged first-choice indices traverses the real assignment fold without writing a word. -/
theorem assignSame (pool : ByteArray) (f : Header.Format) (refs : List Reference) (path : ByteArray) (keep : Bool)
    (clean : 0 ∉ path.data)
    (rows : ∀ r ∈ refs, Role.isPath (Operand.role (Reference.toOperand r)) = true → Operand.role (Reference.toOperand r) = .dynamic 29 ∧
      StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok path ∧ (Operand.index (Reference.toOperand r)) < 256^(Operand.width (Reference.toOperand r))) :
    assign f pool refs (setSearchPath false path) keep = .ok (pool,[]) := by
  let i := fun r : Reference => Operand.index (Reference.toOperand r)
  have result : assign f pool refs (setSearchPath false path) keep =
      .ok (pool,refs.foldl (Resident.writes f (setSearchPath false path) i) []) := by
    apply Resident.assignResident
    all_goals
      intro r hr
      by_cases p : Role.isPath (Operand.role (Reference.toOperand r))
      · obtain ⟨same,read,fits⟩ := rows r hr p
        have resident := Resident.firstStored_of_read read
        simp only [setSearchPath,role,idx,spelling,p,ite_true,i]
        grind
      · simp [setSearchPath,role,spelling,p]
  have stay (acc : Header.Writes) : refs.foldl (Resident.writes f (setSearchPath false path) i) acc = acc := by
    clear result rows
    induction refs generalizing acc with
    | nil => rfl
    | cons _ _ ih => simp [List.foldl_cons,ih,Resident.writes,i,idx]
  exact (stay [] ▸ result)
end Fit

namespace Fit
private def rewritten (path : ByteArray) (r : Reference) :=
  Reference.mk (Reference.toOperand r) ((setSearchPath false path) ((Operand.role (Reference.toOperand r)),Reference.name r)).2

/-- Name evidence is requested at the linked numeric operand's actual index. Reads after
    the first protected suffix may start anywhere, including on its old NUL. -/
def Covered (pre : ByteArray) (free : Nat) (op : Operand) : Prop :=
  if Role.isPath (Operand.role op) then
    Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
  else (∃ name, StringPool.lookup pre (Operand.index op) = .ok name) ∨ pre.size + free ≤ Operand.index op

/-- Successful ordered lookup is its original operand projection plus one name fact per occurrence. -/
private theorem graph (pool : ByteArray) (ops : List Operand) (rs : List Reference) :
    refsIn pool ops = .ok rs ↔ ops = rs.map Reference.toOperand ∧
      ∀ r ∈ rs, StringPool.lookup pool (Operand.index (Reference.toOperand r)) = .ok (Reference.name r) := by
  induction ops generalizing rs with
  | nil => cases rs <;> simp [refsIn,namesAt,pure,Except.pure]
  | cons o os ih =>
    simp only [refsIn,namesAt,List.mapM_cons,bind_assoc,pure_bind]
    change (do let n ← StringPool.lookup pool (Operand.index o); let t ← refsIn pool os
               pure (Reference.mk o n :: t)) = _ ↔ _
    cases head : StringPool.lookup pool (Operand.index o) <;> cases tail : refsIn pool os <;>
      cases rs with
      | nil => simp [bind,Except.bind,pure,Except.pure]
      | cons r rs => cases r; simp_all [bind,Except.bind,pure,Except.pure,List.mem_cons] <;> grind

/-- Transport the complete role-indexed reference roster from an original terminated pool.
    Every hypothesis is about the original operands and strings or the requested edit. -/
theorem fittingRoster {ops : List Operand} {rs : List Reference}
    (pre old path post : ByteArray) (free : Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (original : refsIn (pre ++ old.push 0 ++ post) ops = .ok rs) :
    refsIn (pre ++ StringPool.fillPath old path free ++ post) ops = .ok (rs.map (rewritten path)) ∧
    readings (rs.map (rewritten path)) = (readings rs).map (setSearchPath false path) := by
  have ff := StringPool.fitting pre old path post free fits clean
  dsimp only at ff
  rw [StringPool.fillPath_copy] at ff
  obtain ⟨rfl,look⟩ := (graph ..).mp original
  have each (r : Reference) (hr : r ∈ rs) :
      let op := Reference.toOperand r
      let target := setSearchPath false path (Operand.role op,Reference.name r)
      StringPool.lookup (pre ++ StringPool.fillPath old path free ++ post) (Operand.index op) = .ok target.2 ∧
        Operand.role op = target.1 := by
    let op := Reference.toOperand r
    have cov := covered op (List.mem_map_of_mem hr)
    have original := look r hr
    change StringPool.lookup _ (Operand.index op) = Except.ok ((setSearchPath false path) (Operand.role op,Reference.name r)).2 ∧
      Operand.role op = ((setSearchPath false path) (Operand.role op,Reference.name r)).1
    change StringPool.lookup _ (Operand.index op) = Except.ok _ at original
    by_cases hp : Role.isPath (Operand.role op)
    · simp only [Covered,hp,ite_true] at cov
      simp only [setSearchPath,hp,ite_true]
      exact ⟨cov.2 ▸ StringPool.fillPath_reads _ _ _ _ _ fits clean,cov.1⟩
    · simp only [Covered,hp,Bool.false_eq_true,ite_false] at cov
      simp only [setSearchPath,hp,Bool.false_eq_true,ite_false,eq_self,and_true]
      rcases cov with ⟨s,early⟩ | h
      · exact (ff.2.1 _ _ early).trans ((StringPool.retained _ post (StringPool.retained _ _ early)).symm.trans original)
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
        exact hk ▸ (ff.2.2 k).trans (hk ▸ original)
  constructor
  · apply (graph ..).mpr
    refine ⟨by simp [List.map_map,Function.comp_def,rewritten],?_⟩
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact (each r hr).1
  · simp only [readings,List.map_map]
    apply List.map_congr_left
    intro r hr
    exact Prod.ext (each r hr).2 rfl
theorem roster {v fresh : Image} {src out : ByteArray} {ops : List Operand} {rs : List Reference}
    (pre old path post : ByteArray) (free : Nat)
    (fits : path.size < min free old.size ∨ old.size ≤ free ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (prior : Image.pool v = pre ++ old.push 0 ++ post)
    (pool : Image.pool fresh = pre ++ StringPool.fillPath old path free ++ post)
    (operands : Image.operands v src = .ok ops) (same : Image.operands fresh out = .ok ops)
    (covered : ∀ op ∈ ops, Covered pre (min free old.size) op)
    (original : Image.references v src = .ok rs) :
    Image.references fresh out = .ok (rs.map (rewritten path)) ∧
    readings (rs.map (rewritten path)) = (readings rs).map (setSearchPath false path) := by
  change (do refsIn (Image.pool v) (← Image.operands v src)) = _ at original
  change (do refsIn (Image.pool fresh) (← Image.operands fresh out)) = _ ∧ _
  simp only [operands,same,bind,Except.bind,prior,pool] at original ⊢
  exact fittingRoster pre old path post free fits clean covered original
end Fit
