import Audit
open private refsIn graph rewritten from Roster
open private role idx spelling chosen fixedFold from Resident

open Lean in
run_meta do
  let mut declarations := ""
  for root in [``Fit.Covered, ``Fit.fittingRoster, ``Fit.roster, ``Fit.localRoster, ``Fit.assignSame,
      ``Resident.firstStored, ``Resident.firstStored_of_read, ``Resident.writes, ``Resident.assignResident,
      ``refsIn, ``graph, ``rewritten, ``role, ``idx, ``spelling,
      ``chosen, ``fixedFold] do
    let info ← getConstInfo root
    declarations := declarations ++ s!"{root}: {repr info.type}\n"
  let digest ← IO.Process.run {cmd := "sha256sum"} (some declarations)
  IO.println digest.trimAscii
