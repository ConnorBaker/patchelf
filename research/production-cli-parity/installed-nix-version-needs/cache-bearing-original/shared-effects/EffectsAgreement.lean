import SharedEffects
import OriginalEffects

theorem effects_agree (src text : ByteArray) (dest : String) :
    SourcePlanImage.effects src text dest = CacheFitImage.effects src text dest := rfl
#print axioms effects_agree
