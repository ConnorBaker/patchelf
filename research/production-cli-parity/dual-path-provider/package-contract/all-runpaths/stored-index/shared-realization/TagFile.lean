import Package
import ApplyFile
open PackageRpath
def main := applyFile (fun src w => Subtype.val <$> Action.construct src w) (fun _ rows => rows.map promote)
