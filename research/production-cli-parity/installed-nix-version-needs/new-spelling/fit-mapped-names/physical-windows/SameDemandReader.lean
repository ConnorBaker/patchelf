import WindowElection
import SlotElection
open Patchelf.Elf ClassView
namespace VersionSupport.PoolRecords.Window

theorem same_demand_reader (v : View) (src : ByteArray) (r : PathNameRole) :
    electedDemands v src r = VersionSupport.PoolRecords.electedDemands v src r := rfl

end VersionSupport.PoolRecords.Window
#print axioms VersionSupport.PoolRecords.Window.same_demand_reader
