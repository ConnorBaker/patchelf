import Case
import Fixture
open Editor Editor.Dynamic PackageInput
namespace Resident
def old := "prefix-libvalue.so"
def requests := "watched" :: (List.range (old.length - 1)).map fun j => (old.drop (j+1)).toString
private theorem two : [independent,high].all (fun b => requests.all fun n => (certificate b old n).isSome) := by native_decide
theorem packageFile (src : ByteArray) (original : src ∈ [independent,high]) (name : String) (selected : name ∈ requests) : Result src old name :=
  ((certificate src old name).get (List.all_eq_true.mp (List.all_eq_true.mp two src original) name selected)).down
end Resident
#print axioms Resident.packageFile
