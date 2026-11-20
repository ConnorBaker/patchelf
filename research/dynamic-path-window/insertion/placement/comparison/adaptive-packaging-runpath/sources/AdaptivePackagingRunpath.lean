import PlacedSequenceCore
namespace ElfDenotation.AdaptivePackagingRunpath
open Growth LocalRoles RoleCore
local instance : RelocationNames.QueryPolicy := RelocationNames.aarch64Names

structure Result (src : Buffer) (text : Text) extends PlacedSequence.Result src text where
  policy : String

def fixed (r : PackagingRunpath.Result src text) : Result src text :=
  ⟨⟨r.sequence.middle,r.sequence.output,r.sequence.setEffect,r.sequence.restored,
    r.sequence.middleRoles,r.sequence.finalRoles,r.versions,r.indices⟩,
    match r.sequence.placement with | .pool => "stored/fixed-tail" | .rehome => "rehome"⟩

def run (src : Buffer) (text : Text) : Except String (Result src text) :=
  match PackagingRunpath.pool src text with
  | .ok r => .ok (fixed r)
  | .error first =>
    match PlacedSequence.run src text with
    | .ok r => .ok ⟨r,"compatible interior"⟩
    | .error second =>
      match PackagingRunpath.rehome src text with
      | .ok r => .ok (fixed r)
      | .error third => .error s!"stored/fixed-tail: {first}; interior: {second}; rehome: {third}"

/-- Each alternative is witnessed by original source reader facts, numeric
resources and admitted source footprints. No output qualification is required. -/
def Useful (src : Buffer) (text : Text) : Prop :=
  PackagingRunpath.Useful src text ∨ Nonempty (PlacedSequence.Ready src text)

theorem useful (source : Useful src text) : ∃ r, run src text=.ok r := by
  cases first : PackagingRunpath.pool src text with
  | ok r => exact ⟨fixed r,by simp only [run,first]⟩
  | error one =>
    cases second : PlacedSequence.run src text with
    | ok r => exact ⟨⟨r,"compatible interior"⟩,by simp only [run,first,second]⟩
    | error two =>
      change PackagingRunpath.Useful src text ∨ Nonempty (PlacedSequence.Ready src text) at source
      rcases source with old | candidate
      · change Nonempty (PackageVersionRunpath.Ready src text) ∨
          Nonempty (PackageVersions.PkgRehomeReady src text EagerPlaced.policy) at old
        rcases old with ready | ready
        · obtain ⟨ready⟩ := ready
          obtain ⟨r,yes⟩ := PackagingRunpath.pool_useful ready
          simp [first] at yes
        · obtain ⟨ready⟩ := ready
          obtain ⟨r,yes⟩ := PackagingRunpath.rehome_useful ready
          exact ⟨fixed r,by simp only [run,first,second,yes]⟩
      · obtain ⟨candidate⟩ := candidate
        obtain ⟨r,yes⟩ := PlacedSequence.useful candidate
        simp [second] at yes
end ElfDenotation.AdaptivePackagingRunpath
