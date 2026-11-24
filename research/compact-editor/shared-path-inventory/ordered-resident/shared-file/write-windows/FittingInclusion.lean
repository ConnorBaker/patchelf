import Coverage
import OlderFitting
open Editor Header Dynamic FileReading
open private FitPath.finish from PathConstruction
open private EarlierFitting.finish from OlderFitting
open private Comparison.changeRead Comparison.sameVerified from Inclusion
open private Comparison.both Comparison.id from Coverage
open private Image Image.pool Image.operands Image.operandQuery Image.strtab Image.dynamicObjects Image.objectValues image from Editor.Dynamic
namespace Comparison

attribute [local irreducible] verified Wheel.acquire Fit.BeforeNamed.project Fit.Named.project
  Fit.referencesAt EarlierFitting.fittingNames FitPath.fittingNames BeforeFit.projected Fit.projected

theorem fittingNamesPositive {src raw i g ns path room free fresh} :
    Includes (EarlierFitting.fittingNames src raw i g ns path room free fresh)
      (FitPath.fittingNames src raw i g ns path room free fresh) := by
  unfold EarlierFitting.fittingNames FitPath.fittingNames
  apply Comparison.both (namedInclusion _ _)
  exact fun _ => Comparison.id _

private theorem referencesSame {v b ops want} {p q : ByteArray} (eq : p = q)
    (elect : Image.operands v b = .ok ops) (old : Image.pool v = p) (new : Image.pool v = q) :
    Fit.referencesAt p ops want elect old = Fit.referencesAt q ops want elect new := by cases eq; rfl

theorem finishPositive (s : FitPath.Stage src req) (g : ForcedGeometry.Changed src s.writes) :
    Includes (EarlierFitting.finish s g) (FitPath.finish s g) := by
  unfold EarlierFitting.finish FitPath.finish
  apply common; rintro ⟨bound,room⟩
  apply common; rintro ⟨nums,hn⟩
  apply common; rintro ⟨held⟩
  have win := boundedWindow src s.writes (Image.strtab s.v).file bound
  apply Comparison.both (show Includes _ _ from (referencesSame win _ _ _) ▸ Comparison.id _)
  rintro ⟨rs,refs,wanted⟩
  apply common; rintro ⟨obj,old⟩
  apply common; rintro ⟨free⟩
  apply Comparison.changeRead
  rintro ⟨storage⟩ _
  have newStore : ∀ x ∈ s.clean, let w := Area.mk ((Image.strtab s.v).file.pos+x.1) x.2.size
      w.stop ≤ src.size ∧ Fit.projected src s.writes w = x.2 := by
    intro x hx
    obtain ⟨fits,bytes⟩ := storage x hx
    exact ⟨fits,(boundedWindow _ _ _ fits).symm.trans bytes⟩
  exact ⟨⟨newStore⟩,Comparison.sameVerified _,Comparison.id _⟩
end Comparison

namespace Comparison
attribute [local irreducible] verified Wheel.acquire FitPath.select FitPath.fittingNames EarlierFitting.fittingNames
  FitPath.finish EarlierFitting.finish EarlierFitting.fitting FitPath.fitting BeforeFit.projected Fit.projected

theorem fittingPositive {src path ns} : Includes (EarlierFitting.fitting src path ns) (FitPath.fitting src path ns) := by
  unfold EarlierFitting.fitting FitPath.fitting
  apply common; intro s
  split
  case h_2 => exact fun _ h => by cases h
  rename_i _ i raw heq
  split
  case h_2 => rename_i no; exact (no i raw heq).elim
  rename_i _ j bs heq'
  have same : i = j ∧ raw = bs := by simpa using heq.symm.trans heq'
  obtain ⟨rfl,rfl⟩ := same
  apply common; rintro ⟨one⟩
  apply common; rintro ⟨tabs,read⟩
  apply common; rintro ⟨g,hg⟩
  apply common; rintro ⟨room,free,safe,unchanged⟩
  apply common; rintro ⟨os,obs⟩
  apply Comparison.both fittingNamesPositive; rintro ⟨found⟩
  apply Comparison.both (finishPositive _ _); rintro ⟨done⟩
  apply Comparison.changeRead; rintro ⟨different⟩ _
  have diff := different ∘ (boundedWindow src s.writes (⟨i,raw.size⟩ : Area) room).trans
  exact ⟨⟨diff⟩,Comparison.sameVerified _,Comparison.id _⟩

variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
omit [LawfulMonadLiftT m (StateM σ)] in
theorem nixPlan {src} (eligible : ByteArray → m Bool) (state : σ) :
    Includes (EarlierNix.planM src eligible state) (NixFixup.planM src eligible state) := by
  change Includes (EarlierNix.withFit EarlierFitting.fitting src eligible state) (EarlierNix.withFit FitPath.fitting src eligible state)
  unfold EarlierNix.withFit
  apply common; rintro ⟨⟨⟩,head⟩
  apply common; rintro ⟨_ | ns,found⟩
  · exact Comparison.id _
  dsimp only
  split
  · apply common; rintro ⟨single,noLegacy⟩
    split
    · exact Comparison.id _
    apply common; rintro ⟨cache⟩
    exact Comparison.both fittingPositive fun _ => Comparison.id _
  · exact Comparison.id _

theorem nixFile {src} (eligible : ByteArray → m Bool) (state : σ) :
    Includes (EarlierNix.construct src eligible state) (NixFixup.construct src eligible state) :=
  Comparison.both (nixPlan eligible state) (fun _ => Comparison.id _)
end Comparison
