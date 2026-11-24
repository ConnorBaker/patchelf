import Original
import PathConstruction
open Editor Header Dynamic FileReading
open private image Image Reference Image.ss Image.strtab Image.dynamic Image.pool Image.references Image.dynamicObjects
  Image.atPool Operand Operand.role Reference.toOperand Reference.name namedPair readings require keepDynamicObjects poolFields
  retainIndices place Role.isPath windows observedAt from Editor.Dynamic

set_option linter.unusedSimpArgs false
namespace CachedSource

/-- A fitting retained-path edit with the same source-chosen assignments as the existing bare certificate. -/
def flag (src target : ByteArray) (ws : Writes) (unmarked : cacheMarker src = false)
    (bare : Wheel.Delivered src (emit src ws) (setSearchPath false target)) :
    Option (PLift (edit src (setSearchPath false target) none true = .ok (emit src ws))) := do
  let req := setSearchPath false target
  let ⟨a,picked⟩ ← Wheel.acquire (nameAssignment src req true)
  let v := a.v
  let ⟨ix,permit⟩ ← Wheel.acquire (retainIndices src a.pool a.support.2 a.rs req true a.tags)
  let force := a.rs.any fun r => !Role.isPath (Operand.role (Reference.toOperand r)) && (req (Operand.role (Reference.toOperand r),Reference.name r)).2 != Reference.name r
  let ⟨move,placed⟩ ← Wheel.acquire (place v src a.pool none (some a.support) force)
  let ⟨order⟩ ← verified (ix ++ Image.atPool v a.clean ++ move = ws)
  let ⟨fresh,geom⟩ ← Wheel.predicted src ws
  let view := View.schedule src ws
  let ⟨scope,scopeAt⟩ ← Wheel.acquire (Section.inSections view (Image.ss fresh))
  let ⟨(dyn,str),pair⟩ ← Wheel.acquire (namedPair scope)
  let ⟨fields,fieldAt⟩ ← Wheel.acquire (poolFields v src (Image.strtab fresh).file.pos (Image.strtab fresh).va (Image.strtab fresh).file.len)
  let staged := View.schedule src (ix ++ fields)
  let ⟨owners,oldBytes,others,store⟩ ← verified (
    (dyn.base == (Image.dynamic fresh).base && str.base == (Image.strtab fresh).base && (Image.dynamic fresh).file == (Image.dynamic v).file) = true ∧
    view.area (Image.strtab v).file = emit (Image.pool v) a.clean ∧
    ((Image.ss v).all fun s => s.kind == 8 || s.base == (Image.strtab v).base || view.area s.file == staged.area s.file) = true ∧
    (a.clean.all fun (i,b) => (view.area ⟨(Image.strtab v).file.pos+i,b.size⟩ == b && view.area ⟨(Image.strtab fresh).file.pos+i,b.size⟩ == b)) = true)
  return ⟨by
    change edit src req none true = _
    have stored : (windows v fresh (emit src ws) a.clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true := by
      simpa [windows,view,View.schedule_eq,View.area,View.source,Area.bytes,List.all_map] using store
    have keep : keepDynamicObjects v fresh src (emit src ws) = .ok () := by
      obtain ⟨os,srcObjects,outObjects⟩ := bare.2.2
      simp only [a.input,geom,bind,Except.bind] at srcObjects outObjects
      unfold keepDynamicObjects
      split
      · rfl
      · simp [v,srcObjects,outObjects,bind,Except.bind,require,pure,Except.pure]
    obtain ⟨old,orig,achieved⟩ := bare.2.1
    have precedent := observedAt a.input a.references
    have names := Except.ok.inj (orig.symm.trans precedent)
    cases ha : Image.references fresh (emit src ws) with
    | error e => simp [observe,geom,ha,bind,Except.bind] at achieved
    | ok again =>
      have wanted : readings again = (readings a.rs).map req := by
        simpa only [observe,geom,ha,bind,Except.bind,pure,Except.pure,Except.ok.injEq,names] using achieved
      dsimp only [view,staged] at scopeAt oldBytes others
      simp only [View.schedule_eq] at scopeAt oldBytes others
      have yes (msg : String) : require true msg = .ok () := rfl
      obtain ⟨val,refs,support,retired,pool,tags,hv,hr,hs,hc,hq⟩ := a
      dsimp only at picked permit placed order
      dsimp only [v,force] at scopeAt owners fieldAt keep oldBytes others store stored order placed
      change (Image.strtab val).file.bytes (emit src ws) = _ at oldBytes
      change ((Image.ss val).all fun s => s.kind == 8 || s.base == (Image.strtab val).base || s.file.bytes (emit src ws) == s.file.bytes (emit src (ix ++ fields))) = true at others
      subst ws
      simp only [edit,realize,picked,bind,Except.bind,unmarked,Bool.not_false,Bool.or_true,yes,permit,Bool.true_and,placed,
        witness_ok geom,scopeAt,pair,owners,yes,fieldAt,oldBytes,beq_self_eq_true,others,Bool.true_and,keep,witness_ok ha,wanted,
        eq_self,stored,and_self,dite_true,dite_false,pure,Except.pure,Bool.true_eq_false,ite_false]
      split <;> rfl⟩
end CachedSource
