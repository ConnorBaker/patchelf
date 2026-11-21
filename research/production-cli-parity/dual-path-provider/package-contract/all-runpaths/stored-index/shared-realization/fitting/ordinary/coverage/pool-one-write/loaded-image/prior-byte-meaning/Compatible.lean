import Materialize
import Refines
open Patchelf.Elf.ClassView ObjectBlocks

theorem FastOrigin.sparseAgrees (old : objectPayload v src ls s = .ok result)
    {p : {m : Std.ExtHashMap Nat ByteArray // Normal (s.len,m)}}
    (new : traverse v src ls s (blockConsumer s.len) = .ok p) :
    result = FastOrigin.compact (fun i : Fin s.len => (value (s.len,p.val) i).getD 0) :=
  FastOrigin.agrees old _ fun i => (reads v src ls s i.isLt new).symm
