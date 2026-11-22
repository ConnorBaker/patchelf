import Registered
open Patchelf Elf OriginalField
def ForecastCut.qualify (src raw : ByteArray) :=
  withCut src raw (P:= fun t => PLift t.IsValid)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => require _ "invalid planned typed tree"
#print axioms ForecastCut.qualify
