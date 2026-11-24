import NamesBridge
import PathConstruction
import Complete
open Editor Header Dynamic FileReading Fit FitPath OldSource
open private Image Image.mk Image.strtab Image.pool Image.operandQuery Image.operands Image.references
  Image.objectValues Image.dynamicObjects Reference Reference.toOperand Reference.mk Reference.name
  Operand Operand.mk Operand.role Operand.index Operand.offset Operand.width Role.isPath readings from Editor.Dynamic
open private editedRef finish from PathConstruction
open private refsIn graph rewritten from Roster
open private installed from Complete
open private role idx spelling from Resident
set_option linter.unusedSimpArgs false
namespace OldSource

theorem rosterAccepted {ops : List Operand} {rs : List Reference} (pre old path post : ByteArray) (n : Nat)
    (fits : path.size < min n old.size ∨ old.size ≤ n ∧ path.size = old.size) (clean : 0 ∉ path.data)
    (covered : ∀ op ∈ ops, Covered pre (min n old.size) op)
    (read : refsIn (pre ++ old.push 0 ++ post) ops = .ok rs) :
    refsIn (pre ++ StringPool.fillPath old path n ++ post) ops =
      .ok (rs.map (editedRef (setSearchPath false path))) := by
  obtain ⟨done,_⟩ := fittingRoster pre old path post n fits clean covered read
  rw [done]; congr 1
  apply List.map_congr_left
  intro r hr
  have mem : Reference.toOperand r ∈ ops := ((graph ..).mp read).1 ▸ List.mem_map_of_mem hr
  have own := covered _ mem
  cases r with | mk op name =>
    cases op with | mk tag off width index =>
      by_cases hp : Role.isPath tag
      · change (if Role.isPath tag then _ else _) at own
        have ht : tag = .dynamic 29 := (ite_eq_left hp ▸ own).1
        subst tag; rfl
      · simp [rewritten,editedRef,setSearchPath,role,idx,spelling,hp]

theorem finishAccepted (s : Stage src req) (g : ForcedGeometry.Changed src s.writes)
    (bound : (Image.strtab s.v).file.stop ≤ src.size)
    (clean : s.clean = [(start,raw)]) (tag : s.tags = [])
    (room : (Image.strtab s.v).file.pos + start + raw.size ≤ src.size)
    (nums : ((Image.operandQuery g.after src.size).run).run src = .ok ops)
    (held : Fit.Local.permits (Image.operandQuery g.after src.size).run src s.writes = true)
    (refs : refsIn (Image.pool g.after) ops = .ok (s.rs.map (editedRef req)))
    (objects : Image.dynamicObjects s.v src = .ok obj)
    (kept : Fit.Local.permits (Image.objectValues s.v).run src s.writes = true) :
    (finish s g).isSome := by
  let pos := (Image.strtab s.v).file.pos+start
  have writes : s.writes = [(pos,raw)] := by simp [Stage.writes,tag,clean,pos]
  have within : ∀ w ∈ s.writes, w.1+w.2.size ≤ src.size := by simpa [writes,pos] using room
  have before : g.before = s.v := Except.ok.inj (g.original.symm.trans s.input)
  have p := g.pool
  rw [before,Fit.window src s.writes _ bound] at p
  obtain ⟨elected,reads⟩ := (graph ..).mp refs
  rw [p] at reads
  have spell : ∀ r ∈ s.rs.map (editedRef req),
      (StringPool.lookup (Fit.projected src s.writes (Image.strtab s.v).file) (idx r)).toOption = some (spelling r) :=
    fun r hr => congrArg Except.toOption (reads r hr)
  have store : ∀ x ∈ s.clean, let w := Area.mk ((Image.strtab s.v).file.pos+x.1) x.2.size
      w.stop ≤ src.size ∧ Fit.projected src s.writes w = x.2 := by
    rw [clean]; intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact ⟨room, (Fit.window src s.writes (Area.mk pos raw.size) room).symm.trans (by rw [writes]; exact installed src raw pos (Nat.le_trans (Nat.le_add_right _ _) room))⟩
  simp only [finish,yes (And.intro bound within),got nums,yes (And.intro held elected),yes spell,got objects,yes kept,yes store,bind,Option.bind,pure]
  rfl
end OldSource
