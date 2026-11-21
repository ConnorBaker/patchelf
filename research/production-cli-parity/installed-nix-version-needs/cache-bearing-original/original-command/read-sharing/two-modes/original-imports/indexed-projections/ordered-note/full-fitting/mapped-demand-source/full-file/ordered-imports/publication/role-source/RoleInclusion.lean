import RepairedPublication
import SlimPublication
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles Patchelf.Research.Soname
namespace CacheFitImage.TwoMode.PresentRoles
attribute [local irreducible] needRows CacheRoleMode.selectSchedulesMode sourceModePairAt emit crossSourceFixed
abbrev Keeps (a b : Except ε α) := ∀ x, a=.ok x → b=.ok x

private theorem bindRight (a : Except ε α) (f g : α → Except ε β) (each : ∀ x, Keeps (f x) (g x)) :
    Keeps (a >>= f) (a >>= g) := by
  cases a with
  | error e => intro _ bad; contradiction
  | ok a => exact each a

private theorem bindLeft (a b : Except ε α) (f : α → Except ε β) (each : Keeps a b) :
    Keeps (a >>= f) (b >>= f) := by
  cases h : a with
  | error e => intro _ bad; contradiction
  | ok x => rw [each x h]; exact fun _ eq => eq

private theorem bindIff (a : Except ε α) (f g : α → Except ε β) (p : Prop)
    (each : ∀ x y, f x=.ok y ↔ g x=.ok y ∧ p) (z : β) :
    (a >>= f)=.ok z ↔ (a >>= g)=.ok z ∧ p := by
  cases a with
  | error e => simp [bind,Except.bind]
  | ok a => exact each a z

theorem pair_iff (q : FullOutput force src text pe dest #[file]) (c : SourcePair q.b)
    (valid : Licensed src (q.a.f.words++q.b.x.val) []) (v : View)
    (table : ResolutionCache.Projection.table src (q.a.f.words++q.b.x.val)=.ok v) :
    ∀ z, TwoMode.fromIndependentPair q c valid v table=.ok z ↔
      fromIndependentPair q c valid v table=.ok z ∧ (needRows c.before).all (fun w => w.2.all Array.isEmpty)=true := by
  unfold TwoMode.fromIndependentPair fromIndependentPair
  intro z
  apply bindIff
  rintro ⟨⟨mid,fin,rel⟩,fit⟩ answer
  by_cases k : needRows c.before=needRows c.after
  · by_cases e : (needRows c.before).all (fun w => w.2.all Array.isEmpty)=true
    · unfold demand
      rw [dif_pos (And.intro k e),dif_pos k]
      exact ⟨fun ok => ⟨ok,e⟩,And.left⟩
    · have no : ¬(needRows c.before=needRows c.after ∧ (needRows c.before).all (fun w => w.2.all Array.isEmpty)=true) := fun h => e h.2
      unfold demand
      rw [dif_neg no,dif_pos k]
      constructor
      · intro bad; cases bad
      · intro bad; exact (e bad.2).elim
  · have no : ¬(needRows c.before=needRows c.after ∧ (needRows c.before).all (fun w => w.2.all Array.isEmpty)=true) := fun h => k h.1
    unfold demand
    rw [dif_neg no,dif_neg k]
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad

theorem keepsRoles (q : FullOutput force src text pe dest #[file])
    (valid : Licensed src (q.a.f.words++q.b.x.val) []) (table) :
    Keeps (deriveRoles q valid table) (derive q valid table) := by
  exact bindRight _ _ _ fun c z h => ((pair_iff q c valid _ table z).mp h).1

theorem keepsCommand (force : Bool) (src : ByteArray) (text dest file : String) (version) :
    Keeps (proveOriginal force src text dest file (fun q valid table => deriveRoles q valid table) version)
      (proveOriginal force src text dest file (fun q valid table => derive q valid table) version) := by
  unfold proveOriginal
  split
  · exact bindLeft _ _ _ (keepsRoles _ _ _)
  · exact fun _ h => h

theorem keepsPublic (force : Bool) (src : ByteArray) (text dest file : String) :
    Keeps (SlimPublication.admitted force src text dest file) (RepairedPublication.admitted force src text dest file) :=
  keepsCommand force src text dest file _
end CacheFitImage.TwoMode.PresentRoles
#print axioms CacheFitImage.TwoMode.PresentRoles.keepsPublic
