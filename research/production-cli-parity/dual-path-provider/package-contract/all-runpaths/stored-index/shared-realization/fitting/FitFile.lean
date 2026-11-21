import Fit
import ApplyFile
open PackageRpath
def main (args : List String) := applyFile (fun src wanted => (Fitting.construct src wanted).map Subtype.val)
  (fun wanted old => (Stored.rowsFor wanted old.toList).1.toArray) args
