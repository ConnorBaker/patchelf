import ModeChecked
open Patchelf.Elf ClassView StoredNeeded MappedPathSet VersionSupport.PoolRecords
namespace VersionSupport.Fitting

def checkedFromPlan (src text : ByteArray) (force : Bool) (area : Span) (start n : Nat) :
    Except String {s : PathNameSource // let out := emit src (rangeWords src text area start n)
      pathNameSource src = .ok (some s) ∧ check src s text force out = .ok out ∧
      src ≠ out ∧ VersionReads src out s} :=
  ModeChecked.checkedFromPlan src text force (rangeWords src text area start n) area start n

end VersionSupport.Fitting
