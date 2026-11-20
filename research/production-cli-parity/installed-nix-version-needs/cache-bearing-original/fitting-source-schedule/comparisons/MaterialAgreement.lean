import MaterialEffectsEquality
import EffectsAgreement
namespace SlotComparison

theorem historical_effects (src text : ByteArray) (dest : String) :
    Image.effects src text dest = CacheFitImage.effects src text dest :=
  (effects_eq src text dest).trans (effects_agree src text dest)

end SlotComparison
#print axioms SlotComparison.historical_effects
