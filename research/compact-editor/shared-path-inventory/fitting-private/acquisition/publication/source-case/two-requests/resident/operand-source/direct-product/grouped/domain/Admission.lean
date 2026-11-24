import SourceFile
import FrozenView

open Editor Editor.Header Editor.Dynamic
open private Row Reference Reference.toOperand Reference.name Operand Operand.mk Operand.index Operand.role
  Image Image.pool Image.references versionOperands from Editor.Dynamic
open private role idx spelling from Resident

namespace Admission

/-- Both guard forms admit exactly the same original tag lists and spellings. -/
theorem initial (old desired : ByteArray) (others : List WordRow) :
    ((old != desired && others.all (fun r => r.1 != 1)) = true) ↔
      old ≠ desired ∧ ∀ r ∈ others, r.1 ≠ 1 := by simp

theorem acquired (x : Except String α) :
    (witness x).toOption.map Subtype.val = x.toOption := by cases x <;> rfl

/-- The successful acquisition already provides the sole NEEDED and the repeated source lookup. -/
theorem repeated {src} (s : NeededGeometry.Selection src) :
    (∀ r ∈ s.q.before ++ s.q.after, r.1 ≠ 1) ∧
    let v := Fit.Local.inFile (NeededGeometry.shape s.tables s.f s.dyn s.str s.load s.p s.l (s.q.active s.q.old)) src
    Image.references v src = .ok s.refs ∧
    ∀ r ∈ s.refs, (StringPool.lookup (Image.pool v) (idx r)).toOption = some (spelling r) := by
  refine ⟨s.only, s.readRefs, fun r hr => ?_⟩
  rw [Resident.originalSpellings _ _ s.readRefs r hr]
  rfl

theorem roles (request : List (ByteArray × ByteArray)) (role : Role) (name : ByteArray) :
    (replaceNeeded request (role,name)).1 = role := by
  dsimp only [replaceNeeded]; split <;> rfl

theorem length {ws : Writes} (q : NeededGeometry.Window src f a) (i : Nat) (v : ByteArray) (n : Nat)
    (given : ws = NeededGeometry.assignment q i v n) : ws.length = 2 := by
  rw [given]; rfl

/-- The new four-byte projection computes exactly the previous proof's bytes even on ill-sized inputs. -/
theorem projected (src : ByteArray) (ws : Writes) (i : Nat) :
    FrozenView.projected src ws ⟨i,4⟩ 0 4 = Fit.projected src ws ⟨i,4⟩ := rfl

theorem allFields (src : ByteArray) (ws : Writes) (f : Format) (ss : List (Versions.Named Unit)) :
    (ss.mapM fun s => do return (s.1, s.2.1, ← f.read (FrozenView.projected src ws ⟨s.2.1,4⟩ 0 4) 0 4)) =
      VersionFields.filled src ws f ss := rfl

/-- Both ways of forming the ordered version operands produce the same numeric roster. -/
theorem versionCells (definition : Bool) (ss : List (Versions.Named Unit)) (value : Nat → Nat) :
    ss.map (fun s => Operand.mk (if s.1 then .versionFile else if definition then .versionDef else .versionNeed)
      s.2.1 4 (value s.2.1)) = versionOperands definition (ss.map fun s => (s.1,s.2.1,value s.2.1)) := by
  simp only [versionOperands,List.map_map]; rfl

/-- Any two successful constructors of the public result return identical assignments and output. -/
theorem sameWrites {src old new a b} (p : Resident.ResultAt src old new a) (q : Resident.ResultAt src old new b) :
    a = b ∧ emit src a = emit src b := by
  have eq := Except.ok.inj (p.1.symm.trans q.1)
  exact ⟨eq,congrArg (emit src) eq⟩

end Admission
