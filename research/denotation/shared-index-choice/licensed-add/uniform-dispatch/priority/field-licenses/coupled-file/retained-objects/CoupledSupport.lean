import FromOriginal
open Patchelf.Elf.StoredNeeded
namespace CoupledSupport
abbrev E := Except String
abbrev getRead {α} := @marked α
abbrev demand (p : Prop) [Decidable p] := EarlierRoot.needProof p
end CoupledSupport
