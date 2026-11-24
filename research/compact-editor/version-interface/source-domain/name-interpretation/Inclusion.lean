import PriorPath
import PriorWheel
import PriorFile
import PriorNix
import PriorSlot
open Editor Header Dynamic FileReading
open private Reference Reference.toOperand Image Image.pool Image.operands Image.references readings from Editor.Dynamic
open private role idx spelling from Resident
open private refsIn graph from Roster
open private finish from PathConstruction
open private oldFinish editedRef oldNames from PriorPath
namespace Fit
theorem localRoster_of_reads {pool ops rs want} (h : refsIn pool ops = .ok rs) (wanted : readings rs = want) :
    localRoster pool ops want = some ⟨rs,h,wanted⟩ := by simp [localRoster,witness_ok h,Except.toOption,wanted]

end Fit

private abbrev Includes (a b : Option α) := ∀ x, a = some x → b = some x
private abbrev Extends (new old : Option α) := Includes old new
private theorem common {a : Option α} {f g : α → Option β}
    (h : ∀ x, a = some x → Includes (f x) (g x)) : Includes (a.bind f) (a.bind g) := by
  rintro z ok
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.bind_eq_some_iff.mpr ⟨x,hx,h x hx z rest⟩
private theorem leftBind {a : Option α} {f : α → Option β} {b : Option β}
    (h : ∀ x, Includes (f x) b) : Includes (a.bind f) b := by
  rintro z ok
  obtain ⟨x,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact h x z rest

private theorem rightBind {a : Option α} {b : Option β} {g : α → Option β} {x}
    (ha : a = some x) (h : Includes b (g x)) : Includes b (a.bind g) := by simpa only [ha,Option.bind_some] using h

namespace FitPath
theorem carriesFinish (s : Stage src req) (g : ForcedGeometry.Changed src s.writes) :
    Includes (oldFinish s g) (finish s g) := by
  unfold oldFinish finish
  apply common; rintro ⟨bound,room⟩ _
  apply common; rintro ⟨nums,hn⟩ _
  apply leftBind; rintro ⟨held,elected⟩
  apply leftBind; rintro ⟨spells⟩
  have reading := (graph ..).mpr ⟨elected,fun r hr => okOfSome (spells r hr)⟩
  simp only [verified,held,dite_true,Fit.localRoster_of_reads reading (oldNames req s.rs)]
  exact fun _ h => h
end FitPath

namespace Wheel
theorem carriesTicket (src old new : ByteArray) : Includes (Prior.ticket src old new) (ticket src old new) := by
  unfold Prior.ticket ticket
  apply common; rintro ⟨v,hv⟩ _
  apply common; rintro ⟨rs,hr⟩ _
  apply common; rintro ⟨program⟩ _
  cases repEq : rs.find? (fun r => (replaceNeeded [(old,new)] (role r,spelling r)).2 != spelling r) with
  | none => exact fun _ h => h
  | some r =>
    apply leftBind; rintro ⟨clean⟩
    apply leftBind; rintro ⟨roles⟩
    apply leftBind; rintro ⟨changed⟩
    apply common; rintro ⟨support,orig⟩ _
    apply common; rintro ⟨retired,ret⟩ _
    apply common; rintro ⟨empty⟩ _
    apply common; rintro ⟨⟨pool,ix⟩,picked⟩ _
    apply leftBind; rintro ⟨chosen⟩
    apply common; rintro ⟨absent⟩ _
    apply common; rintro ⟨permit⟩ _
    apply common; rintro ⟨move,placed⟩ _
    apply common; rintro ⟨fresh,geom⟩ _
    apply common; rintro ⟨stored⟩ _
    apply common; rintro ⟨ops,ho⟩ _
    apply leftBind; rintro ⟨numeric⟩
    have ⟨found,wanted⟩ := Prior.chosenNames _ hr (stored.trans chosen) (ho.trans (congrArg Except.ok numeric)) roles changed
    change (do refsIn (Image.pool fresh) (← Image.operands fresh _)) = _ at found
    simp only [ho,stored,bind,Except.bind] at found
    apply rightBind (Fit.localRoster_of_reads found wanted)
    exact fun _ h => h
end Wheel

namespace FitPath
theorem carriesCertify (src : ByteArray) (req : Request) (tag : Nat) :
    Includes (Prior.certify src req tag) (certify src req tag) := by
  unfold Prior.certify certify
  apply common; intro s _
  split
  · rename_i shape
    split <;> rename_i same
    · have h := shape.symm.trans same
      simp only [List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩ := h
      apply common; rintro g _
      apply common; rintro ⟨put⟩ _
      intro z h
      obtain ⟨⟨done⟩,got,rest⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨⟨done⟩,carriesFinish _ _ _ got,rest⟩
    · grind
  · exact fun _ h => by contradiction
theorem carriesFitting (src path : ByteArray) (ns : Names) :
    Includes (Prior.fitting src path ns) (fitting src path ns) := by
  unfold Prior.fitting fitting
  apply common; intro s _
  split
  · rename_i shape
    split <;> rename_i same
    · have h := shape.symm.trans same
      simp only [List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,_⟩ := h
      apply common; rintro ⟨one⟩ _
      apply common; rintro ⟨table,hd⟩ _
      apply common; rintro ⟨g,hg⟩ _
      apply common; rintro ⟨room,free,safe,unchanged⟩ _
      apply common; rintro ⟨obj,observed⟩ _
      apply common; rintro ⟨printed⟩ _
      intro z h
      obtain ⟨⟨done⟩,got,rest⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨⟨done⟩,carriesFinish _ _ _ got,rest⟩
    · grind
  · exact fun _ h => by contradiction
end FitPath

namespace Wheel
theorem carriesFile (src : ByteArray) (file old new path : String) :
    Includes (oldConstruct src file old new path) (construct src file old new path) := by
  have firstStep : Includes (oldFirst src file old new path) (first src file old new path) := by
    unfold oldFirst first
    intro z h
    obtain ⟨a,got,rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨a,FitPath.carriesCertify _ _ _ _ got,rest⟩
  unfold oldConstruct construct
  intro z h
  obtain ⟨⟨a,stage,finish⟩,had,h⟩ := Option.bind_eq_some_iff.mp h
  apply Option.bind_eq_some_iff.mpr
  refine ⟨_,firstStep _ had,?_⟩
  obtain ⟨⟨b,done⟩,hb,rest⟩ := Option.bind_eq_some_iff.mp h
  refine Option.bind_eq_some_iff.mpr ⟨⟨b,done⟩,?_,rest⟩
  unfold Prior.second at hb
  obtain ⟨t,ht,eq⟩ := Option.map_eq_some_iff.mp hb
  exact Option.map_eq_some_iff.mpr ⟨t,carriesTicket _ _ _ _ ht,eq⟩
end Wheel

namespace NixFixup
variable {m : Type → Type} {σ : Type} [Monad m] [MonadLiftT m (StateM σ)] [LawfulMonadLiftT m (StateM σ)]
theorem carriesPackage (src : ByteArray) (eligible : ByteArray → m Bool) (state : σ) :
    Includes (oldConstruct src eligible state) (construct src eligible state) := by
  have plan : Includes (oldPlanM src eligible state) (planM src eligible state) := by
    unfold oldPlanM planM
    apply common; rintro ⟨⟨⟩,head⟩ _
    apply common; rintro ⟨_ | ns,found⟩ _
    · exact fun _ h => h
    · dsimp only
      split
      · rename_i shape
        change Extends _ _
        split
        · rename_i same
          obtain rfl := (List.cons.inj (shape.symm.trans same)).1
          change Includes _ _
          apply common; rintro ⟨single,noLegacy⟩ _
          try dsimp only
          split
          · rename_i eq
            try simp only [eq,dite_true]
            exact fun _ h => h
          · rename_i different
            try simp only [different,dite_false]
            apply common; rintro ⟨cache⟩ _
            intro z h
            obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
            exact Option.bind_eq_some_iff.mpr ⟨a,FitPath.carriesFitting _ _ _ _ ha,rest⟩
        · grind
      · exact fun _ h => by contradiction
  unfold oldConstruct construct
  intro z h
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a,plan _ ha,rest⟩
end NixFixup

namespace Fit
open private fittingAction from Slot
theorem carriesAction (rev : Bool) (src : ByteArray) (text : String) :
    Includes (Prior.oldAction rev src text) (fittingAction rev src text) := by
  unfold Prior.oldAction fittingAction
  apply common; rintro ⟨⟨⟩,head⟩ _
  apply common; rintro ⟨_ | ns,found⟩ _
  · exact fun _ h => h
  · dsimp only
    split
    · rename_i first dep second old shape
      change Extends _ _
      split
      · rename_i same
        have h := shape.symm.trans same
        simp only [List.cons.injEq,Prod.mk.injEq] at h
        obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩ := h
        change Includes _ _
        apply common; rintro ⟨shape,diff,literal,cache⟩ _
        intro z h
        obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨a,FitPath.carriesFitting _ _ _ _ ha,rest⟩
      · grind
    · exact fun _ h => by contradiction

theorem carriesQualify {src text result} (h : Prior.qualify src text = .ok result) :
    qualify src text = .ok result := by
  unfold Prior.qualify Prior.qualifiedAction at h
  unfold qualify qualifiedAction
  cases old : Prior.oldAction false src text with
  | none => simp [old,Except.map] at h
  | some x =>
    rw [carriesAction _ _ _ _ old]
    simpa only [old] using h
end Fit
