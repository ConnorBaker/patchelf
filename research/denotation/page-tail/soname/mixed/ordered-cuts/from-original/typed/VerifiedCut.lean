import CutValidity
open Patchelf Elf OriginalField
def VerifiedCut.qualify (src raw : ByteArray) :=
  withCut src raw (P:= fun t => PLift t.IsValid) (CutValidity.source src raw)
#print axioms VerifiedCut.qualify
