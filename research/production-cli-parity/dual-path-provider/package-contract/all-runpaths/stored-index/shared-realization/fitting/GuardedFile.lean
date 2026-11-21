import Guarded
import ApplyFile
open PackageRpath
def main (args : List String) := applyFile (fun src w => (Fitting.guarded src w).map Subtype.val)
  (fun w old => (Stored.rowsFor w old.toList).1.toArray) args
