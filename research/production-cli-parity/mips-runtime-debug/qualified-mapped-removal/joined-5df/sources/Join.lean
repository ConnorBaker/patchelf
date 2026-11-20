import SourceRoleCapture
import MipsNormal
import MipsGates
import PrimaryIdentity

namespace Patchelf.Elf.ClassView.MipsRemoval
open StoredNeeded MipsPrelude
abbrev InputName := "libfoo.so".toUTF8
abbrev edit := keptDynamicStrings [InputName] false
abbrev RoleResults := List (Nat × List MipsPrelude.Result)

def agrees (old actual : RoleResults) := old.all fun (pg,rs) =>
  (actual.lookup pg).any fun observed => observed == rs.map (fun (word,refs) => (word,edit refs))

/-- Every qualification reads only the original and its proposed source word equations. -/
structure Available (src : ByteArray) where
  syntaxOK : _root_.MipsRemoval.Spelling
  source : Primary src InputName
  p : SourcePlan
  prepared : prepare src [InputName] false = .ok p
  licensed : Licensed src p.words p.reads
  worlds : Worlds
  geom : Geometry src p.words source.v worlds
  resources : ∀ w ∈ worlds, ∀ o ∈ w.2.2, Nonempty (SourceRole src p.words InputName source.v w.2.1 o)
  old : RoleResults
  selected : source.v.mipsRoles src false = .ok old
  linked : (source.refs == edit p.linked) = true
  needsEdit : agrees old old = false
  compatible : agrees old (old.map (applyWorld edit)) = true
  mips : linuxMips32 src = true
  class32 : (src[4]? == some 1 || src[5]? == some 2) = true
  framed : (_root_.MipsRemoval.gates src p.words).isOk = true

theorem Available.effects (a : Available src) :
    let out := emit src a.p.words
    removeMappedMips src [InputName] false = .ok out ∧
    view out = .ok a.source.v ∧ a.source.v.dynamicStrings out = .ok a.source.refs ∧
    a.source.v.mipsRoles out false = .ok (a.old.map (applyWorld edit)) ∧
    (retainMipsRoles src src (some edit)).isOk = false ∧ retainMipsRoles src out (some edit) = .ok () := by
  dsimp only
  obtain ⟨post,_,_,ext⟩ := election _ a.geom.selected a.geom.ident a.worlds a.geom.frame
  have linked := (linked_frame _ _ _ _ a.geom.shstr a.geom.dynamic a.geom.strtab a.geom.linked).trans a.source.linked
  have newRoles := roles_after a.geom edit (fun w hw o ho => (a.resources w hw o ho).elim (fun r => r.data (ext w hw o ho)))
  rw [a.selected] at newRoles
  change a.source.v.mipsRoles (emit src a.p.words) false = .ok (a.old.map (applyWorld edit)) at newRoles
  have first : removeMappedMips src [InputName] false = .ok (emit src a.p.words) := by
    simp only [removeMappedMips,a.prepared,DynamicRows.write_useful a.licensed,post,linked,
      show (a.source.refs == keptDynamicStrings [InputName] false a.p.linked) = true from a.linked,
      need,if_true,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨first,post,linked,newRoles,?_,?_⟩
  · simp only [retainMipsRoles,a.mips,↓reduceIte,
      a.source.header,Option.isNone_some,a.selected,Bind.bind,Except.bind,Pure.pure,Except.pure]
    change (need (agrees a.old a.old) _).isOk = false
    rw [a.needsEdit];rfl
  · simp only [retainMipsRoles,a.mips,↓reduceIte,
      a.source.header,post,Option.isNone_some,a.selected,newRoles,Bind.bind,Except.bind,Pure.pure,Except.pure]
    change need (agrees a.old (a.old.map (applyWorld edit))) _ = .ok ()
    rw [a.compatible];rfl

theorem Available.removed (a : Available src)
    (operands : retainRuntimeRelocations src (emit src a.p.words) = .ok ()) :
    removeMipsOrPrimary src [InputName] false = .ok (emit src a.p.words) := by
  obtain ⟨mapped,_,_,_,miss,_⟩ := a.effects
  simp only [removeMipsOrPrimary,a.source.identity,show (retainMipsRoles src src
    (some (keptDynamicStrings [InputName] false))).isOk = false from miss,
    Bool.false_eq_true,↓reduceIte,mapped,operands,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Available.file (a : Available src) (dbg : Bool) (w w' : Void IO.RealWorld)
    (reading : IO.FS.readBinFile "INPUT" w = .ok src w') :
    Patchelf.CLI.flagFile _root_.MipsRemoval.args (_root_.MipsRemoval.opts dbg) "INPUT" w =
      _root_.MipsRemoval.write (emit src a.p.words) w' := by
  obtain ⟨_,_,_,_,_,roles⟩ := a.effects
  cases hg : _root_.MipsRemoval.gates src a.p.words with
  | error e => have h := a.framed; rw [hg] at h; cases h
  | ok g =>
    exact _root_.MipsRemoval.file_at src _ g.cacheReads g.cacheReads dbg w w' reading a.class32 a.mips
      (a.removed g.operands) g.cache g.cacheOut roles
theorem Available.public (a : Available src) (initial : Void IO.RealWorld)
    (reach : _root_.MipsRemoval.Reached src initial) :
    main _root_.MipsRemoval.argv initial = _root_.MipsRemoval.command (emit src a.p.words) initial := by
  apply _root_.MipsRemoval.normal a.syntaxOK src _ initial reach
  exact a.file
end Patchelf.Elf.ClassView.MipsRemoval
