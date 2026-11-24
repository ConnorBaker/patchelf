import VersionFields
import ComparisonModel
open Editor Editor.Header Editor.Dynamic Acquisition FileReading Wheel
open private Reference Image Image.operandQuery Image.operands Image.dynamicObjects Image.objectValues image from Editor.Dynamic
open private View.imageAt View.image_source from WheelDirectory
namespace Comparison

def Includes (old fresh : Option α) := ∀ z, old = some z → fresh = some z

theorem common (x : Option β) (f g : β → Option α) (h : ∀ v, Includes (f v) (g v)) :
    Includes (x >>= f) (x >>= g) := by cases x <;> simp_all [Includes]

private theorem acquisition (x : Except String α) (v : α) (h : x = .ok v) :
    acquire x = some ⟨v,h⟩ := by cases h; rfl

private theorem image_complete {src ws fresh} (h : image (emit src ws) = .ok fresh) :
    predicted src ws = some ⟨fresh,h⟩ := by
  have projected : View.imageAt (View.schedule src ws) = .ok fresh := by
    rw [View.schedule_eq,View.image_source]; exact h
  unfold predicted
  rw [acquisition _ _ projected]; rfl

open private held from ComparisonModel

private theorem changeRead (x : Option β) (y : Option γ) (f : β → Option α) (g : γ → Option α)
    (go : ∀ v, x = some v → ∃ u, y = some u ∧ Includes (f v) (g u)) :
    Includes (x >>= f) (y >>= g) := by
  intro z h
  cases hx : x with
  | none => simp [hx] at h
  | some v =>
    obtain ⟨u,hy,rest⟩ := go v hx
    exact (by simpa [hy] using rest z (by simpa [hx] using h))

private theorem operandView {src ws fresh ops} (h : Image.operands fresh (emit src ws) = .ok ops) :
    let v := View.schedule src ws
    v.run (Image.operandQuery fresh v.size).run = .ok ops := by
  simpa only [View.schedule_eq,View.run_source,View.source_size,Image.operands] using h

private theorem objectView {src ws fresh objects} (h : Image.dynamicObjects fresh (emit src ws) = .ok objects) :
    (View.schedule src ws).run (Image.objectValues fresh).run = .ok objects := by
  rw [View.schedule_eq,View.run_source]; exact h

open private role spelling from Resident
attribute [local irreducible] BeforeWheel.predicted Wheel.predicted BeforeWheel.operands held Wheel.acquire verified View.schedule View.run

theorem sourceInclusion (src : ByteArray) (req : Request) (finish : ∀ (resident : Bool) (ws : Writes) (fresh : Image),
    image (emit src ws) = .ok fresh →
    (Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) → Option α) :
    Includes (BeforeWheel.withNames src req finish) (Wheel.withNames src req finish) := by
  unfold BeforeWheel.withNames Wheel.withNames
  apply common; rintro ⟨v,hv⟩
  apply common; rintro ⟨rs,hr⟩
  apply common; rintro ⟨program⟩
  dsimp only
  cases rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) with
  | none => exact fun _ h => h
  | some _ =>
    apply common; rintro ⟨support,orig⟩
    apply common; rintro ⟨retired,ret⟩
    apply common; rintro ⟨empty⟩
    apply common; rintro ⟨⟨pool,original⟩,picked⟩
    apply common; rintro ⟨absent⟩
    apply common; rintro ⟨ix,permit⟩
    apply common; rintro ⟨move,placed⟩
    apply changeRead; rintro ⟨fresh,geom⟩ _
    refine ⟨⟨fresh,geom⟩,image_complete geom,?_⟩
    apply common; rintro ⟨stored⟩
    apply changeRead; rintro ⟨ops,ho⟩ _
    refine ⟨⟨ops,operandView ho⟩,acquisition _ _ _,?_⟩
    apply common; rintro ⟨selected,reread,wanted⟩
    apply common; rintro ⟨os,oldObj⟩
    apply changeRead; rintro ⟨after,_,newObj⟩ _
    refine ⟨⟨after,objectView newObj⟩,acquisition _ _ _,?_⟩
    exact fun _ h => h

end Comparison

namespace Comparison
open Editor.Versions
theorem boundedWindow (src : ByteArray) (ws : Writes) (a : Area) (h : a.stop ≤ src.size) :
    BeforeFit.projected src ws a = Fit.projected src ws a :=
  (BeforeFit.window src ws a h).symm.trans (Fit.window src ws a h)

theorem retainedFromSites (src : ByteArray) (ws : Writes) (f : Format) (p size n : Nat) (d : Bool)
    (ss : List (Named Unit)) (elected : (sites f src.size p size n d).run.run src = .ok ss)
    (room : p + size ≤ src.size) (safe : Fit.Local.permits (sites f src.size p size n d).run src ws = true)
    (fits : ∀ s ∈ ss, s.2.1+4 ≤ src.size) :
    BeforeVersion.filled src ws f ss = VersionFields.filled src ws f ss :=
  (BeforeVersion.fromSites src ws f p size n d ss elected room safe fits).symm.trans
    (VersionFields.fromSites src ws f p size n d ss elected room safe fits)
end Comparison

namespace Comparison
open private View.tableAt View.table_source from WheelDirectory

private theorem table_complete {src ws head p sh} (h : table (emit src ws) head p = .ok sh) :
    projectedTable src ws head p = some ⟨sh,h⟩ := by
  have projected : View.tableAt (View.schedule src ws) head p = .ok sh := by
    rw [View.schedule_eq,View.table_source]; exact h
  unfold projectedTable
  rw [acquisition _ _ projected]; rfl

private theorem sameVerified {p : Prop} [Decidable p] (h : p) : verified p = some ⟨h⟩ := by
  simp [verified,h]

open Fit.Named
attribute [local irreducible] verified Wheel.acquire BeforeWheel.projectedTable Wheel.projectedTable
  BeforeFit.projected Fit.projected namedIn Section.stringTable

private theorem pathEq {x y : PathInput src ws} (a : x.dyn = y.dyn) (b : x.str = y.str)
    (c : x.pool = y.pool) (d : x.words = y.words) : x = y := by
  cases x; cases y; simp_all

theorem namedInclusion (src : ByteArray) (ws : Writes) :
    Includes (Fit.BeforeNamed.project src ws) (Fit.Named.project src ws) := by
  unfold Fit.BeforeNamed.project Fit.Named.project
  apply common; rintro ⟨bounded,room,fixed⟩
  apply common; rintro ⟨⟨⟩,ok⟩
  apply changeRead; rintro ⟨sh,hs⟩ _
  refine ⟨⟨sh,hs⟩,table_complete hs,?_⟩
  apply common; rintro ⟨names,hn⟩
  apply common; rintro ⟨bn⟩
  have scopeEq := boundedWindow src ws names.file bn
  apply changeRead; rintro ⟨dyn,hd⟩ _
  have hd' := hd
  rw [scopeEq] at hd'
  refine ⟨⟨dyn,hd'⟩,acquisition _ _ hd',?_⟩
  apply changeRead; rintro ⟨str,ht⟩ _
  have ht' := ht
  rw [scopeEq] at ht'
  refine ⟨⟨str,ht'⟩,acquisition _ _ ht',?_⟩
  apply changeRead; rintro ⟨data,db,sb,last,aligned⟩ _
  have sp := boundedWindow src ws str.file sb
  have dp := boundedWindow src ws dyn.file db
  refine ⟨⟨data,db,sb,?_,aligned⟩,sameVerified _,?_⟩
  · simpa only [←sp] using last
  · apply changeRead; rintro ⟨rs,hrows⟩ _
    have hrows' := hrows
    rw [dp] at hrows'
    refine ⟨⟨rs,hrows'⟩,acquisition _ _ hrows',?_⟩
    intro z h
    obtain rfl := Option.some.inj h
    apply congrArg some
    exact pathEq rfl rfl sp.symm rfl
end Comparison
