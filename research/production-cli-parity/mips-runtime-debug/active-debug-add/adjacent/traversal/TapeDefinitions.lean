import ProjectedHeaders
import MipsRowScan
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded NeededReplacement
def ordered (f : Format) (rs : Array (Nat × Nat)) :=
  #[(21,0)] ++ rs.map fun (k,v) =>
    (k,if k==0x70000035 then (v+256^f.word-f.dynamic.size)%256^f.word else v)

def cell (f : Format) (t : Span) (i : Nat) : Span := ⟨t.pos+i*f.dynamic.size,f.dynamic.size⟩

theorem fieldAt (f : Format) (b : ByteArray) (s : Span) (len : s.len = f.dynamic.size) (k : Slot) :
    f.field b f.dynamic s.pos k = f.field (s.bytes b) f.dynamic 0 k := by
  have read := fieldExtract f b f.dynamic s.pos s.len 0 k (by simp [len])
  simpa only [Nat.add_zero] using read

end Patchelf.Elf.ClassView.DebugCapacityProof
