import Projection
open Patchelf Elf ClassView
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion

theorem paired_first (f : Format) (a : PlacementWrites × ByteArray) (s b k n) :
    Projects (pairedWord f a s b k n) (a.1.word s b k n) Prod.fst := by
  intro y hy
  unfold pairedWord at hy
  cases hp : a.1.word s b k n with
  | error e => rw [hp] at hy; contradiction
  | ok p =>
    rw [hp] at hy
    cases hb : f.put a.2 s b k n with
    | error e => rw [hb] at hy; contradiction
    | ok out =>
      rw [hb] at hy
      cases hy
      rfl

theorem paired_second (f : Format) (a : PlacementWrites × ByteArray) (s b k n) :
    Projects (pairedWord f a s b k n) (f.put a.2 s b k n) Prod.snd := by
  intro y hy
  unfold pairedWord at hy
  cases hp : a.1.word s b k n with
  | error e => rw [hp] at hy; contradiction
  | ok p =>
    rw [hp] at hy
    cases hb : f.put a.2 s b k n with
    | error e => rw [hb] at hy; contradiction
    | ok out =>
      rw [hb] at hy
      cases hy
      rfl

/-- Both actual room writers succeed from original geometry, and interpreting
    the recorded original-selected words gives exactly the ordinary bytes. -/
theorem room_fusion (v : View) (source : ByteArray) (area : Span) (page : Nat)
    (keep : Nat → Prop) (resources : FitsGeometry v source area page keep) :
    ∃ (p : PlacementWrites) (out : ByteArray),
      roomFields v source (⟨source.size,#[]⟩ : PlacementWrites) area page PlacementWrites.word =
        .ok (advance v source area page,p) ∧
      makeRoom v source source area page = .ok (advance v source area page,out) ∧
      p.apply v.format source source = .ok out ∧ p.size = out.size ∧ out.size = source.size := by
  obtain ⟨y,run,replay⟩ := room_from_source v source area page keep resources
  have first := project_room v source area page (pairedWord v.format) PlacementWrites.word
    Prod.fst (paired_first v.format) ((⟨source.size,#[]⟩ : PlacementWrites),source) _ run
  have second := project_room v source area page (pairedWord v.format) v.format.put
    Prod.snd (paired_second v.format) ((⟨source.size,#[]⟩ : PlacementWrites),source) _ run
  exact ⟨y.1,y.2,first,second,replay⟩

#print axioms room_fusion
end Patchelf.Research.FieldFusion
