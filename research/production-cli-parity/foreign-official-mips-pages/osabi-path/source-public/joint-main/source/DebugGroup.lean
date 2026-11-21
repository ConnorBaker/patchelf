import GroupFile
open Patchelf Elf ClassView CLI
namespace GroupDispatch
set_option maxHeartbeats 1200000
set_option smartUnfolding false
theorem debugPhase (a p : FlagArgs) (opts : Options) (debug : Bool) (path : System.FilePath)
    (src text : ByteArray) (name : String) :
    mipsOsAbiPath a p {opts with debug} path src text name = mipsOsAbiPath a p opts path src text name := rfl
end GroupDispatch
