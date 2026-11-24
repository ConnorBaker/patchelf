import PriorNames
import PriorPath
open Editor Header Dynamic Acquisition FileReading Wheel
open private refsIn from Roster
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image imageAt readings pathRetirement assign retainIndices hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt Image.operandQuery from Editor.Dynamic
namespace Migration

def Includes (old new : Option α) := ∀ x, old = some x → new = some x
theorem acquire_ok (h : x = Except.ok a) : acquire x = some ⟨a,h⟩ := by cases h; rfl
theorem verify_ok (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
theorem predicted_ok {src ws g} (h : image (emit src ws) = .ok g) :
    predicted src ws = some ⟨g,h⟩ := by
  have placed : imageAt (View.schedule src ws) = .ok g := by rw [View.schedule_eq]; exact h
  unfold predicted; rw [acquire_ok placed]; rfl
private theorem refsOf {v b rs} (h : Image.references v b = .ok rs) :
    ∃ ops, Image.operands v b = .ok ops ∧ refsIn (Image.pool v) ops = .ok rs := by
  change (do refsIn (Image.pool v) (← Image.operands v b)) = _ at h
  cases hx : Image.operands v b with
  | error e => simp only [hx,bind,Except.bind] at h; contradiction
  | ok a => exact ⟨a,rfl,by simpa only [hx,bind,Except.bind] using h⟩
private theorem roster_ok {v b rs ops want} (hr : refsIn (Image.pool v) ops = .ok rs)
    (nums : Image.operands v b = .ok ops) (goal : readings rs = want) :
    ∃ out, Fit.referencesAt (Image.pool v) ops want nums rfl = some out := by
  simp only [Fit.referencesAt,Fit.localRoster,witness_ok hr,Except.toOption,
    goal,dite_eq_left,bind,Option.bind,pure,Option.some.injEq]; exact ⟨_,rfl⟩

set_option linter.unusedSimpArgs false
attribute [local irreducible] acquire verified Fit.referencesAt predicted Fit.projected retainIndices

def Call (α : Type) (src : ByteArray) (req : Request) := ∀ (resident : Bool) (ws : Writes) (fresh : Image),
    image (emit src ws) = .ok fresh → (Delivered src (emit src ws) req ∧
    (resident = true → ∀ page, edit src req page = .ok (emit src ws))) → StoredPaths src (emit src ws) req → Option α
theorem sourcePlan {src req} (a : NameAssignment src req false)
    (plan : nameAssignment src req false = .ok a) (program : hasProgram (Image.ps a.v) = true)
    (cache : cacheMarker src = false)
    (permitted : retainIndices src a.pool a.support.2 a.rs req false a.tags = .ok ix)
    (placed : place a.v src a.pool none (some a.support) false = .ok move)
    (fixed : (!a.clean.isEmpty && !move.isEmpty) = false)
    (writes : ix ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ move = ws)
    (geom : image (emit src ws) = .ok g)
    (action : Delivered src (emit src ws) req ∧
      ((a.pool.size == (Image.pool a.v).size) = true → ∀ page, edit src req page = .ok (emit src ws)))
    (store : StoredPaths src (emit src ws) req) (finish : Call α src req) :
    Wheel.withWrites src req finish = finish (a.pool.size == (Image.pool a.v).size) ws g geom action store := by
  obtain ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ := a
  dsimp only at *
  subst ws
  let ws := ix ++ retired.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ move
  let out := emit src ws
  obtain ⟨before,hbefore,hout⟩ := action.1.2.1
  obtain ⟨os,hold,hnew⟩ := action.1.2.2
  have oldObj : Image.dynamicObjects v src = .ok os := by simpa only [hv,bind,Except.bind] using hold
  have obj : Image.dynamicObjects g out = .ok os := by simpa only [geom,bind,Except.bind] using hnew
  obtain rfl := Except.ok.inj (hbefore.symm.trans (observedAt hv hr))
  change (do return readings (← Image.references (← image out) out)) = _ at hout
  change image out = .ok g at geom
  simp only [geom,bind,Except.bind] at hout
  cases href : Image.references g out with
  | error err => simp only [href] at hout; contradiction
  | ok chosen =>
    obtain ⟨ops,ho,hro⟩ := refsOf href
    obtain ⟨final,ready⟩ := roster_ok hro ho (show readings chosen = _ from Except.ok.inj (by simpa only [href,pure,Except.pure] using hout))
    have operand : (View.schedule src ws).run (Image.operandQuery g (View.schedule src ws).size).run = .ok ops := by
      simpa only [View.schedule_eq,View.run_source,View.source_size,Image.operands] using ho
    have objects : (View.schedule src ws).run (Image.objectValues g).run = .ok os := by rw [View.schedule_eq,View.run_source]; exact obj
    obtain ⟨wins,winall,each⟩ := store
    change image (emit src ws) = .ok g at geom
    change pathWindows src (emit src ws) req = .ok wins at winall
    simp only [pathWindows,hv,hr,hs,hc,geom,bind,Except.bind,pure,Except.pure] at winall
    obtain rfl := Except.ok.inj winall
    have stored : ∀ x ∈ retired,
        Fit.projected src ws ⟨(Image.strtab v).file.pos+x.1,x.2.size⟩ = x.2 ∧
        Fit.projected src ws ⟨(Image.strtab g).file.pos+x.1,x.2.size⟩ = x.2 := by
      intro x member
      simpa only [Fit.projected,View.schedule_eq,View.source,Area.bytes] using each _ (List.mem_map_of_mem member)
    dsimp only [out,ws] at geom operand ready objects stored
    simp only [Wheel.withWrites,plan,Except.toOption,bind,Option.bind,verify_ok _ program,verify_ok _ cache,
      acquire_ok permitted,acquire_ok placed,verify_ok _ fixed,predicted_ok geom,acquire_ok operand,
      ready,acquire_ok oldObj,acquire_ok objects,verify_ok _ rfl,verify_ok _ stored]
end Migration

open Editor Header Dynamic FileReading Wheel FitPath Migration
open private Image Image.ps Image.pool Image.strtab Image.dynamic Image.names Image.active Image.references Image.editReads
  image hasProgram pathRetirement assign place require Reference Reference.name Reference.toOperand
  Operand Operand.role Operand.offset Operand.index Operand.width Role.isPath readings windows keepDynamicObjects
  retainIndices readPath stringTag Row.tag Row.value from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Migration
theorem stagePlan {src req} (s : Stage src req) (geom : image (emit src s.writes) = .ok g)
    (pages : ∀ page, edit src req page = .ok (emit src s.writes))
    (store : StoredPaths src (emit src s.writes) req) (objs : KeptObjects src (emit src s.writes))
    (finish : Call α src req) :
    ∃ h, Wheel.withWrites src req finish = finish true s.writes g geom h store := by
  have yes (msg : String) : require true msg = .ok () := rfl
  have picked : nameAssignment src req false = .ok s.toNameAssignment := by
    simp only [nameAssignment,witness_ok s.input,bind,Except.bind,witness_ok s.references,s.program,
      Bool.true_or,yes,witness_ok s.reads,witness_ok s.retired,witness_ok s.assigned,pure,Except.pure]
  have ph : ∀ page, place s.v src s.pool page (some s.support) false = .ok [] := by
    intro page;rw [s.fits]; simp only [place,s.size,beq_self_eq_true,ite_true];rfl
  have done : Delivered src (emit src s.writes) req := ⟨pages none,(edit_reads (pages none)).1,objs⟩
  have all := sourcePlan s.toNameAssignment picked s.program s.uncached
    (by simp [retainIndices,s.permitted];rfl) (ph none) (by simp) (ws := s.writes)
    (by simp [Stage.writes]) geom ⟨done,fun _ => pages⟩ store finish
  have same : (s.pool.size == (Image.pool s.v).size) = true := by rw [s.fits,s.size]; exact beq_self_eq_true _
  exists ⟨done,fun _ => pages⟩
  change _ = finish (s.pool.size == (Image.pool s.v).size) _ _ _ _ _ at all
  generalize (s.pool.size == (Image.pool s.v).size) = flag at same all
  cases same
  exact all

attribute [local irreducible] FitPath.select ForcedGeometry.certify FitPath.oldFinish verified FitPath.fittingNames
theorem forced {src req tag} : Includes (oldCertify src req tag) (FitPath.certify src req tag) := by
  intro z h
  unfold oldCertify at h
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next i x p b shape =>
    obtain ⟨g,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨put⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨done,storage,obj⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold FitPath.certify
    have w := g.reframe put
    apply Eq.trans (stagePlan s w.updated done storage obj _).choose_spec
    simp only [verify_ok _ rfl,bind,Option.bind,put,ForcedGeometry.writes,beq_self_eq_true,guard,decide_true,
      pure,Option.some.injEq]; rfl
  next _ _ => contradiction
end Migration

open Editor Header Dynamic FileReading Wheel FitPath Migration
open private Image Image.ps Image.pool Image.strtab Image.dynamic Image.names Image.active Image.references Image.editReads
  image hasProgram pathRetirement assign place require Reference Reference.name Reference.toOperand
  Operand Operand.role Operand.offset Operand.index Operand.width Role.isPath readings windows keepDynamicObjects
  retainIndices readPath stringTag Row.tag Row.value from Editor.Dynamic
set_option linter.unusedSimpArgs false
namespace Migration
theorem fittingNamesOk {src raw i v ns path room free emitted} {prf}
    (held : oldFittingNames src raw i v ns path room free emitted = some prf) :
    fittingNames src [(i,raw)] (Fit.Local.inFile v (emit src [(i,raw)])) ns path emitted = some prf := by
  unfold oldFittingNames at held
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp held
  obtain ⟨⟨owner,strings,seen⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  have roles : (Image.names (Fit.Local.inFile v (emit src [(i,raw)]))).toOption = some ns := by
    have hh := prf.down.1
    simpa only [Dynamic.read,emitted,bind,Except.bind,Except.toOption] using congrArg Except.toOption hh
  unfold fittingNames
  have chosen := And.intro owner (And.intro strings seen)
  apply Option.bind_eq_some_iff.mpr; refine ⟨p,hp,?_⟩
  apply Option.bind_eq_some_iff.mpr; refine ⟨_,verify_ok _ chosen,?_⟩
  apply Option.bind_eq_some_iff.mpr; exact ⟨_,verify_ok _ roles,by cases prf; rfl⟩

theorem fitted {src path ns} : Includes (oldFitting src path ns) (FitPath.fitting src path ns) := by
  intro z h
  unfold oldFitting at h
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next i raw shape =>
    obtain ⟨⟨one⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨tables,hd⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨g,hg⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨room,free,safe,unchanged⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨obj,obs⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨original,emitted,_,_⟩ := Fit.Local.geometryObjects src raw i room free tables hd hg safe unchanged obs
    obtain ⟨⟨named⟩,qualifies,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨done,store,objects⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨changed⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    let f := Fit.Local.inFile g (emit src [(i,raw)])
    have geom : image (emit src s.writes) = .ok f := by rw [one];exact emitted
    unfold FitPath.fitting
    apply Eq.trans (stagePlan s geom done store objects _).choose_spec
    have transport {q : Writes} (hw : q = [(i,raw)]) (geo : image (emit src q) = .ok f) :
        ∃ pr, fittingNames src q f (namesAfter ns path) path geo = some pr := by
      subst q; exact ⟨_,fittingNamesOk qualifies⟩
    obtain ⟨pr,ready⟩ := transport one geom
    have licensed := And.intro (rfl : true=true) (And.intro room changed)
    simp only [one]
    apply Option.bind_eq_some_iff.mpr; refine ⟨_,verify_ok _ licensed,?_⟩
    apply Option.bind_eq_some_iff.mpr; exact ⟨_,ready,by cases pr; rfl⟩
  next _ _ => contradiction
end Migration

open Editor Header Dynamic FileReading Wheel FitPath Migration
open private Image Image.ps Image.pool Image.strtab Image.dynamic Image.names Image.active Image.references Image.editReads
  image hasProgram pathRetirement assign place require Reference Reference.name Reference.toOperand
  Operand Operand.role Operand.offset Operand.index Operand.width Role.isPath readings windows keepDynamicObjects
  retainIndices readPath stringTag Row.tag Row.value from Editor.Dynamic
set_option linter.unusedSimpArgs false
open private role spelling from Resident
set_option linter.unusedSimpArgs false
attribute [local irreducible] Wheel.acquire Wheel.predicted Fit.referencesAt verified
namespace Migration
theorem names {src req} (finish : ∀ (r : Bool) (ws : Writes) (g : Image), image (emit src ws) = .ok g →
    (Delivered src (emit src ws) req ∧ (r = true → ∀ page, edit src req page = .ok (emit src ws))) → Option α) :
    Includes (oldWithNames src req finish) (withNames src req finish) := by
  intro z h
  unfold oldWithNames at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,rs,support,retired,pool,tags,hv,hr,hs,hc,hq⟩ := a
  obtain ⟨⟨prog⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next r yes =>
    obtain ⟨⟨empty⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases empty
    obtain ⟨⟨cache⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ix,permit⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨move,placed⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨g,geom⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨stored⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ops,opsRead⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨results,read,goal⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨old,oo⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨fresh,ofresh⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨kept⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    have store : StoredPaths src (emit src (ix++move)) req := ⟨[],by
      simp only [pathWindows,hv,hr,hs,hc,geom,bind,Except.bind,pure,Except.pure,windows,List.map_nil],by simp⟩
    let a : NameAssignment src req false := ⟨v,rs,support,[],pool,tags,hv,hr,hs,hc,hq⟩
    have run (act : Delivered src (emit src (ix++move)) req ∧
          ((pool.size == (Image.pool v).size) = true → ∀ page, edit src req page = .ok (emit src (ix++move))))
        (h : finish _ _ _ geom act = some z) : withNames src req finish = some z := by
      unfold withNames
      apply Eq.trans (sourcePlan a (okOfSome ha) prog cache permit placed (by simp [a])
        (by simp [a]) geom act store _)
      exact h
    exact run _ h
  next _ _ => contradiction
end Migration

#print axioms Migration.names
#print axioms Migration.forced
#print axioms Migration.fitted
