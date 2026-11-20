import AppIntervalContents
import WatchedResult
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Research.Apps
abbrev Obstruction (src : ByteArray) (qs : Request) (key : ByteArray) :=
  ∀ dst, observe dst qs=observe src qs → NixReference.query dst key≠false

def obstruction (src : ByteArray) (qs : Request) (key : ByteArray) :
    Except String (Option (PLift (Obstruction src qs key))) := do
  if width : key.size=32 then
    match read : observe src qs with
    | .error err => throw err
    | .ok r =>
      if hit : hasHash r key=true then
        return some ⟨fun _ same => no_absent width read hit same⟩
      else return none
  else throw "expected a full registered 32-byte key"
end Patchelf.Research.Apps
namespace Patchelf.Research.WatchedPublication

theorem noEffects (width : keys.old.size=32) (read : Apps.observe src [q]=.ok r)
    (hit : Apps.hasHash r keys.old=true) : ¬Nonempty (Effects src prepared text q keys desired) := by
  rintro ⟨effect⟩
  have present := Apps.retained_hash width read hit effect.observed
  exact effect.absent ((NixReference.query_iff_infix width).mp present)

/-- Optional actual caller: refuse an impossible conjunction before cache/path construction. -/
def feasibleDeactivate (src : ByteArray) (text : String) (q : Span)
    (keys : CacheWord.Keys) (excluded : UInt8) := do
  match ← Apps.obstruction src [q] keys.old with
  | some _ => throw "retained application interval contains the obsolete reference"
  | none => deactivate src text q keys excluded

theorem successful_unchanged (width : keys.old.size=32)
    (ran : deactivate src text q keys excluded=.ok result) :
    feasibleDeactivate src text q keys excluded=.ok result := by
  unfold feasibleDeactivate Apps.obstruction
  split
  next hw =>
    split
    next err read =>
      have bad := read.symm.trans result.1.originalRead
      contradiction
    next r read =>
      have same : r=result.1.watch := Except.ok.inj (read.symm.trans result.1.originalRead)
      subst r
      split
      next hit => exact False.elim (noEffects width result.1.originalRead hit ⟨result.2.2⟩)
      next => exact ran
  next hw => exact False.elim (hw width)

end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.noEffects
