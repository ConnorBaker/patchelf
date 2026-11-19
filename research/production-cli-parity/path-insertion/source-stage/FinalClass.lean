import Operational
import RetainedSegmentCheck
import Assembly

namespace Patchelf.Research.SourceStage
open Elf ClassView ClassWrites ProductionInsertion

private instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk data => change (data == data) = true; simp

private theorem checked (a : Input) (src text mid : ByteArray) (tag : Nat) (w : View)
    (parsed : view (copyPool (a.payload src text) mid (a.pos src)) = .ok w)
    (machine : w.format.field (copyPool (a.payload src text) mid (a.pos src)) w.format.header 0 .machine ≠ 8)
    (named : w.dynamicStrings (copyPool (a.payload src text) mid (a.pos src)) = .ok (a.refs.push (tag,text)))
    (runtime : runtimeStrings w (copyPool (a.payload src text) mid (a.pos src)) = .ok (a.refs.push (tag,text)))
    (retained : RetainedSegments.check a.v w src (copyPool (a.payload src text) mid (a.pos src)) = .ok ()) :
    checkedOutput a src text tag mid = .ok (copyPool (a.payload src text) mid (a.pos src)) := by
  let out := copyPool (a.payload src text) mid (a.pos src)
  have mips : repairMipsRldMap a.v src w out = .ok out := by
    change (if (w.format.field out w.format.header 0 .machine != 8) then (Except.ok out : Except String ByteArray) else _) = Except.ok out
    rw [if_pos (bne_iff_ne.mpr machine)]
  unfold checkedOutput
  dsimp only []
  rw [parsed]
  dsimp only [bind,Except.bind]
  rw [mips]
  dsimp only [bind,Except.bind]
  rw [named]
  dsimp only [bind,Except.bind]
  rw [runtime]
  simp only [beq_self_eq_true,Bool.and_self]
  have good : need true "dynamic readback differs" = .ok () := rfl
  rw [good]
  dsimp only []
  generalize e : (forIn [:a.v.segments.size] PUnit.unit _ : Except String Unit) = result
  change RetainedSegments.check a.v w src out = .ok () at retained
  unfold RetainedSegments.check at retained
  dsimp only [RetainedSegments.foreign,bind,Except.bind] at retained
  generalize z : (forIn [:a.v.segments.size] PUnit.unit _ : Except String Unit) = result' at retained
  have equal : result = result' := by
    rw [←e,←z]
    congr 1
  rw [←equal] at retained
  cases result with
  | error err => cases retained
  | ok u => rfl

theorem stage_checked (a : Input) (src : ByteArray) (s : String) (ns : ClassView.Section)
    (old : Array (Nat × Nat)) (di po dynOwner : Fin a.v.segments.size)
    (m : Materials a.v src (a.placement src s.toUTF8 29) a.pool a.dyn ns s false old a.refs di po dynOwner)
    (machine : sourceHeader src .machine ≠ 8)
    (loadKind : ∀ prior, a.v.segments[a.load]? = some prior → prior.kind = 1)
    (resources : RetainedSegments.Resources a.v src (a.placement src s.toUTF8 29) (a.payload src s.toUTF8)) :
    let p := a.placement src s.toUTF8 29
    let payload := a.payload src s.toUTF8
    let w := stagedView a.v src p
    ∃ mid, originalStage a.v src p a.pool payload = .ok mid ∧
      let out := copyPool payload mid p.off
      checkedOutput a src s.toUTF8 29 mid = .ok out ∧ view out = .ok w ∧
      w.dynamicStrings out = .ok (a.refs.push (29,s.toUTF8)) ∧
      runtimeStrings w out = .ok (a.refs.push (29,s.toUTF8)) := by
  intro p payload w
  obtain ⟨mid,built,parsed,named,runtime⟩ := assembled a.v src p a.pool a.dyn ns s false old a.refs di po dynOwner m
  have sm := source_metadata _ _ _ m.geometry m.seen m.bounds
  have prog := selected_program _ _ _ m.fits m.phClear sm m.geometry.headerFits
  have other := foreign_program _ _ _ sm m.geometry.headerFits prog
  have ps : p.poolSize = payload.size := m.payloadSize
  have fit : p.off+payload.size ≤ src.size := by rw [←ps]; exact m.copyFits
  have ph (i : Nat) (hi : i < sourceHeader src .phnum) :
      sourceHeader src .phoff+i*sourceHeader src .phentsize+le64.program.size ≤ p.off := by
    have n := Nat.mul_le_mul_right (sourceHeader src .phentsize) (show i+1 ≤ sourceHeader src .phnum from hi)
    simp only [Nat.add_mul,Nat.one_mul] at n
    have h := m.geometry.headerFits.ph
    have bound : sourceHeader src .phoff + sourceHeader src .phnum * sourceHeader src .phentsize ≤ p.off := m.afterSourcePHT
    omega
  have sh (i : Nat) (_ : i < sourceHeader src .shnum) :
      p.off+payload.size ≤ sourceHeader src .shoff+i*sourceHeader src .shentsize := by
    rw [←ps]; exact Nat.le_trans m.beforeSHT (Nat.le_add_right _ _)
  obtain ⟨same,run,r,kept⟩ := RetainedSegments.original_checked a.v src p a.pool payload m.free m.fits
    m.geometry m.seen m.bounds other loadKind fit resources m.afterHeader ph sh
  have eq : same = mid := Except.ok.inj (run.symm.trans built)
  subst same
  change view (copyPool payload mid p.off) = .ok w at parsed
  rw [parsed] at kept
  have word : w.format.field (copyPool payload mid p.off) w.format.header 0 .machine ≠ 8 := by
    change le64.field (copyPool payload mid p.off) le64.header 0 .machine ≠ 8
    rw [field_after_copy le64 le64.header mid payload p.off 0 (r.size ▸ fit) (Or.inl m.afterHeader),r.header]
    exact machine
  exact ⟨mid,built,checked a src s.toUTF8 mid 29 w parsed word named runtime kept,parsed,named,runtime⟩


private theorem dispatch (a : Input) (src text out : ByteArray) (page : Nat) (g : Gates a src text 29 page)
    (inserted : insertDynamicString src text 29 false none page false = .ok out) :
    setClassPath src text false none page false = .ok out := by
  unfold setClassPath
  rw [g.parsed]
  change (do let refs ← a.v.dynamicStrings src; if refs.any _ then _ else _) = _
  rw [g.strings]
  change (if a.refs.any _ then _ else _) = _
  rw [g.noPath (by decide)]
  exact inserted

private theorem bind_ok {α β : Type} {action : Except String α} {next : α → Except String β}
    {x : α} {y : β} (step : action = .ok x) (rest : next x = .ok y) :
    (action >>= next) = .ok y := by rw [step]; exact rest

private theorem from_stage (a : Input) (src text mid out : ByteArray) (page : Nat) (g : Gates a src text 29 page)
    (built : originalStage a.v src (a.placement src text 29) a.pool (a.payload src text) = .ok mid)
    (post : checkedOutput a src text 29 mid = .ok out) :
    setClassPath src text false none page false = .ok out := by
  apply dispatch a src text out page g
  apply (ordinary_equation a src text 29 page false g).trans
  exact bind_ok (next := checkedOutput a src text 29) built post

/-- The normal class dispatcher returns the byte array whose two fresh interpretations
    the source-qualified construction established. -/
theorem original_insert (a : Input) (src : ByteArray) (s : String) (ns : ClassView.Section)
    (old : Array (Nat × Nat)) (di po dynOwner : Fin a.v.segments.size) (page : Nat)
    (g : Gates a src s.toUTF8 29 page)
    (m : Materials a.v src (a.placement src s.toUTF8 29) a.pool a.dyn ns s false old a.refs di po dynOwner)
    (machine : sourceHeader src .machine ≠ 8)
    (loadKind : ∀ prior, a.v.segments[a.load]? = some prior → prior.kind = 1)
    (resources : RetainedSegments.Resources a.v src (a.placement src s.toUTF8 29) (a.payload src s.toUTF8)) :
    let p := a.placement src s.toUTF8 29
    let payload := a.payload src s.toUTF8
    let w := stagedView a.v src p
    ∃ mid, originalStage a.v src p a.pool payload = .ok mid ∧
      let out := copyPool payload mid p.off
      setClassPath src s.toUTF8 false none page false = .ok out ∧ view out = .ok w ∧
      w.dynamicStrings out = .ok (a.refs.push (29,s.toUTF8)) ∧
      runtimeStrings w out = .ok (a.refs.push (29,s.toUTF8)) := by
  intro p payload w
  obtain ⟨mid,built,post,parsed,named,runtime⟩ := stage_checked a src s ns old di po dynOwner m machine loadKind resources
  exact ⟨mid,built,from_stage a src s.toUTF8 mid _ page g built post,parsed,named,runtime⟩

end Patchelf.Research.SourceStage
