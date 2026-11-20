import DirectAdapters
import WPAdapters
open AllFactsTrial
private def checks (i : Nat) : Except String (PLift True) :=
  if i == 2 then .error "first" else if i == 3 then .error "later" else .ok ⟨True.intro⟩
example : VersionSupport.allFacts checks [0,2,3] = .error "first" := rfl
example : VersionSupport.allFacts checks [3,2] = .error "later" := rfl
example : (VersionSupport.allFacts checks []).isOk = true := rfl
example : (VersionSupport.allFacts checks [0,0,1]).isOk = true := rfl
#print axioms AllFactsTrial.each_ok
#print axioms AllFactsTrial.covered_direct
#print axioms AllFactsTrial.pools_direct
#print axioms AllFactsTrial.covered_wp
#print axioms AllFactsTrial.pools_wp
