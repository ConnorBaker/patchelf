import ElfTheory.FirstPath
namespace ElfTheory.FirstPath
open Editor Editor.Header

/-- The selected path has the licensed width when its original pool fits in the source. -/
theorem path_payload_width (p : Plan src name) (bound : p.pool.file.stop ≤ src.size) :
    p.payload.size = p.pool.file.len + name.size + 1 := by
  unfold Area.stop at bound
  simp [Plan.payload,Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left bound,
    ByteArray.size_append,ByteArray.size_push,Nat.add_assoc]

/-- The installed bytes and application effects specialize to the previous complete schedule. -/
example (p : Plan src name) : p.writes =
    p.metadata ++ [(p.installAt,p.appended),(p.original.root.named.file.pos,p.raw)] := rfl

/-- The underlying interface even accepts one more byte than the offer licensed. -/
example (p : Backing src n) : Writes :=
  p.install (ByteArray.mk (Array.replicate (n p.pool+1) 0)) []

end ElfTheory.FirstPath
