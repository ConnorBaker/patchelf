import SplitDemandLicense
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds
namespace FitRights
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

/-- Apply to the common successful declaration returned by callbackSplitDemands.
Identity still short-circuits, and both remaining import reads retain their error order. -/
theorem check_after_demands (left : atSource src s=.ok demands) (right : atSource out t=.ok demands) :
    check src s out t = (do
      if out == src then return
      need ((← importsAt src s demands) == (← importsAt out t demands))
        "retained relocated import binding changed") := by
  unfold check
  split <;> simp_all [compareReadings,need,bind,Except.bind,pure,Except.pure]
end FitRights
#print axioms FitRights.check_after_demands
