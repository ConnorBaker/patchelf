import AppendDomain
namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RelocationNames RuntimeSymbolBindings SymbolRunpathChoice
local instance : QueryPolicy := aarch64Names

private theorem stored_ready (c : Context src) (hit : SymbolRunpathChoice.stored c text=.ok result) : StoredReady c text := by
  unfold SymbolRunpathChoice.stored at hit
  cases actual : MonadAttach.attach (PoolSlot.prepare src text) with
  | error e => simp only [actual,Bind.bind,Except.bind] at hit; contradiction
  | ok ap =>
    obtain ⟨p,prepared⟩ := ap
    simp only [actual,Bind.bind,Except.bind] at hit
    split at hit
    · rename_i ok
      exact ⟨⟨p.before,p.slots.next,p.slots.got,p.code.index,p.source,p.slots.room,p.code.denotes⟩,ok⟩
    · contradiction

private theorem fresh_ready (c : Context src) (hit : SymbolRunpathChoice.fresh c text=.ok result) : FreshReady c text := by
  unfold SymbolRunpathChoice.fresh at hit
  cases actual : MonadAttach.attach (SingleSourceNewText.run src text) with
  | error e => simp only [actual,Bind.bind,Except.bind] at hit; contradiction
  | ok ap =>
    obtain ⟨x,ran⟩ := ap
    simp only [actual,Bind.bind,Except.bind] at hit
    split at hit
    · rename_i ok
      obtain ⟨o,h,ps,pl,owner,last,hh,hp,hd,ho,g⟩ := x.admitted
      obtain rfl := Except.ok.inj (ran.symm.trans (SingleSourceNewText.run_realize hh hp hd ho g))
      exact ⟨o,h,ps,pl,owner,last,hh,hp,hd,ho,g,ok⟩
    · contradiction

private theorem fixed_ready (hit : PackagingRunpath.pool src text=.ok result) :
    Nonempty (PackageVersionRunpath.Ready src text) := by
  unfold PackagingRunpath.pool at hit
  cases a : MonadAttach.attach (NormalRunpath.pool src text PackageVersionRunpath.permits) with
  | error e => simp only [a,Bind.bind,Except.bind] at hit; contradiction
  | ok r =>
    obtain ⟨ins,_,setHit,_,_,_⟩ := NormalRunpath.pool_trace r.property
    obtain ⟨p,c,hs|hf⟩ := selected_branch setHit
    · exact ⟨⟨p,c,Or.inl ⟨stored_ready c hs.1,Bool.and_eq_true_iff.mpr ⟨hs.2.1,hs.2.2⟩⟩⟩⟩
    · exact ⟨⟨p,c,Or.inr ⟨fresh_ready c hf.1,Bool.and_eq_true_iff.mpr ⟨hf.2.1,hf.2.2⟩⟩⟩⟩

private theorem oldRehomeReady (hit : PackagingRunpath.rehome src text=.ok result) :
    Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy) := by
  unfold PackagingRunpath.rehome at hit
  cases a : MonadAttach.attach (PackageVersions.runPackageSequence src text EagerPlaced.policy) with
  | error e => simp only [a,Bind.bind,Except.bind] at hit; contradiction
  | ok r =>
    obtain ⟨p,_⟩ := PackageVersions.package_sequence_sound r.property
    exact ⟨p⟩

private theorem placedReady (hit : PlacedSequence.run src text=.ok result) :
    Nonempty (PlacedSequence.Ready src text) := by
  unfold PlacedSequence.run at hit
  cases hp : RelocationNames.prepare src with
  | error e => simp only [hp,Bind.bind,Except.bind] at hit; contradiction
  | ok p =>
    cases hc : SymbolRunpathChoice.capture src with
    | error e => simp only [hp,hc,Bind.bind,Except.bind] at hit; contradiction
    | ok c =>
      cases hv : MonadAttach.attach (PackageVersions.captureAt src p.input) with
      | error e => simp only [hp,hc,hv,Bind.bind,Except.bind] at hit; contradiction
      | ok data =>
        cases ins : PlacedSymbolChoice.run c text (PlacedSequence.extra p data.val) with
        | error e => simp only [hp,hc,hv,ins,Bind.bind,Except.bind] at hit; contradiction
        | ok r => exact ⟨⟨p,c,data.val,data.property,r.plan⟩⟩

theorem old_success_source (hit : AdaptivePackagingRunpath.run src text=.ok result) :
    AdaptivePackagingRunpath.Useful src text := by
  unfold AdaptivePackagingRunpath.run at hit
  cases a : PackagingRunpath.pool src text with
  | ok r => exact Or.inl (Or.inl (fixed_ready a))
  | error e =>
    cases b : PlacedSequence.run src text with
    | ok r => exact Or.inr (placedReady b)
    | error e' =>
      cases c : PackagingRunpath.rehome src text with
      | ok r => exact Or.inl (Or.inr (oldRehomeReady c))
      | error e'' => simp [a,b,c] at hit

theorem old_success_supported (hit : AdaptivePackagingRunpath.run src text=.ok result) :
    ∃ out,run src text=.ok out := useful (domain_iff.mpr (old_success_source hit))
end ElfDenotation.PackagingAppend

namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RelocationNames RuntimeSymbolBindings SymbolRunpathChoice
local instance : QueryPolicy := aarch64Names

private theorem attach_error {a : Except String α} (h : a=.error e) : MonadAttach.attach a=.error e := by cases h; rfl

private noncomputable def choose_ready (p : RelocationNames.Plan src) (c : Context src)
    {data : PackageVersions.Data} {text : Text} {result : Insertion p c data text}
    (h : choose p c data text=.ok result) (got : PackageVersions.captureAt src p.input=.ok data) : Ready src text := by
  classical
  by_cases permitted : extra p data (storedWrites c.runtime)=true
  · cases st : SymbolRunpathChoice.stored c text with
    | ok r => exact ⟨p,c,data,got,Or.inl ⟨stored_ready c st,permitted⟩⟩
    | error e =>
      cases placed : PlacedSymbolChoice.run c text (extra p data) with
      | ok r => exact ⟨p,c,data,got,Or.inr ⟨r.plan⟩⟩
      | error e' =>
        have no : MonadAttach.attach (SymbolRunpathChoice.stored c text)=.error e := attach_error st
        simp only [choose,permitted,↓reduceDIte,no,Except.map,placed,Bind.bind,Except.bind] at h
        contradiction
  · cases placed : PlacedSymbolChoice.run c text (extra p data) with
    | ok r => exact ⟨p,c,data,got,Or.inr ⟨r.plan⟩⟩
    | error e => simp only [choose,permitted,placed,Bind.bind,Except.bind] at h; contradiction

private theorem poolReady (hit : pool src text=.ok result) : Nonempty (Ready src text) := by
  unfold pool at hit
  cases hp : RelocationNames.prepare src with
  | error e => simp only [hp,Bind.bind,Except.bind] at hit; contradiction
  | ok p =>
    cases hc : SymbolRunpathChoice.capture src with
    | error e => simp only [hp,hc,Bind.bind,Except.bind] at hit; contradiction
    | ok c =>
      cases hv : MonadAttach.attach (PackageVersions.captureAt src p.input) with
      | error e => simp only [hp,hc,hv,Bind.bind,Except.bind] at hit; contradiction
      | ok data =>
        cases ins : choose p c data.val text with
        | error e => simp only [hp,hc,hv,ins,Bind.bind,Except.bind] at hit; contradiction
        | ok r => exact ⟨choose_ready p c ins data.property⟩

theorem success_source (hit : run src text=.ok result) : Useful src text := by
  unfold run at hit
  cases a : pool src text with
  | ok r => exact Or.inl (poolReady a)
  | error e =>
    cases b : rehome src text with
    | error err => simp [a,b] at hit
    | ok r =>
      unfold rehome at b
      cases raw : MonadAttach.attach (PackageVersions.runPackageSequence src text EagerPlaced.policy) with
      | error e => simp only [raw,Bind.bind,Except.bind] at b; contradiction
      | ok q =>
        obtain ⟨p,_⟩ := PackageVersions.package_sequence_sound q.property
        exact Or.inr ⟨p⟩

theorem success_iff :
    (∃ r,run src text=.ok r) ↔ ∃ r,AdaptivePackagingRunpath.run src text=.ok r := by
  constructor
  · rintro ⟨_,r⟩
    exact AdaptivePackagingRunpath.useful (domain_iff.mp (success_source r))
  · rintro ⟨_,r⟩
    exact old_success_supported r
end ElfDenotation.PackagingAppend

namespace ElfDenotation.PackagingAppend
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

def readings (src : Buffer) := (SymbolRunpathChoice.observe src, geometry src,
  RelocationNames.observe src,PackageVersions.observe src,EagerVersym.observe src)

private theorem three_agree (left : SameThree f s m d) (right : SameThree f s m' d') :
    f m=f m' ∧ f d=f d' := by
  obtain ⟨a,as_,am,ad⟩ := left
  obtain ⟨b,bs,bm,bd⟩ := right
  cases Except.ok.inj (as_.symm.trans bs)
  exact ⟨am.trans bm.symm,ad.trans bd.symm⟩

private theorem role_agree (a : RolePlacementOperations.Preserved s d) (b : RolePlacementOperations.Preserved s f) :
    geometry d=geometry f ∧ RelocationNames.observe d=RelocationNames.observe f := by
  obtain ⟨g,_,old,o⟩ := a
  obtain ⟨g',_,old',o'⟩ := b
  exact ⟨g.trans g'.symm,o.trans (old.symm.trans (old'.trans o'.symm))⟩

theorem readings_agree (r : Result s t) (other : AdaptivePackagingRunpath.Result s t) :
    readings r.middle=readings other.middle ∧ readings r.output=readings other.output := by
  obtain ⟨a,b,src,mid⟩ := r.effect
  obtain ⟨a',b',src',mid'⟩ := other.effect
  obtain ⟨ab,bb⟩ := Prod.mk.inj (Except.ok.inj (src.symm.trans src'))
  cases Prod.mk.inj ab |>.2
  cases bb
  obtain ⟨gm,qm⟩ := role_agree r.middleRoles other.middleRoles
  obtain ⟨go,qo⟩ := role_agree r.finalRoles other.finalRoles
  obtain ⟨vm,vo⟩ := three_agree r.versions other.versions
  obtain ⟨em,eo⟩ := three_agree r.indices other.indices
  exact ⟨by simp only [readings,mid.trans mid'.symm,gm,qm,vm,em],
    by simp only [readings,r.restored.trans other.restored.symm,go,qo,vo,eo]⟩
end ElfDenotation.PackagingAppend
