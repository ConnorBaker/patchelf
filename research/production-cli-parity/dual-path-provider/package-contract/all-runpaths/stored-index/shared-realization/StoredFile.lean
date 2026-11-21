import Stored
import ApplyFile
open PackageRpath
def main := applyFile (fun src w => Subtype.val <$> Stored.construct src w)
  (fun w rows => (Stored.rowsFor w rows.toList).1.toArray)
