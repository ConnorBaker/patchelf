import MappedPair
import CountPair
open Patchelf Elf ClassView StoredNeeded
namespace StoredMapped
def actual (src : ByteArray) (ws : Words) (raw : ByteArray) (v : View) (ls : List LoadPages) (o : Nat) :
    Except String (Pair src ws raw v ls o) :=
  fromOriginal src ws raw v ls o (StoredMeaning.counts src ws v ls)
end StoredMapped
#print axioms StoredMapped.actual
