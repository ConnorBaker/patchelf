import ProjectedHeaders
import MipsRowScan
namespace Patchelf.Elf.ClassView.DebugCapacityProof
open StoredNeeded NeededReplacement
def ordered (f : Format) (rs : Array (Nat × Nat)) :=
  #[(21,0)] ++ rs.map fun (k,v) =>
    (k,if k==0x70000035 then (v+256^f.word-f.dynamic.size)%256^f.word else v)

def cell (f : Format) (t : Span) (i : Nat) : Span := ⟨t.pos+i*f.dynamic.size,f.dynamic.size⟩

deriving instance DecidableEq for Span
private local instance : DecidableEq ByteArray := fun ⟨a⟩ ⟨b⟩ => decidable_of_iff (a = b) (by simp)

/-- Source byte of origin and the one special encoded operand. -/
def record (src : ByteArray) (f : Format) (t : Span) (old : Array (Nat × Nat)) (i : Nat) :=
  match i with
  | 0 => StoredNeeded.encode f f.word 21 ++ StoredNeeded.encode f f.word 0
  | i+1 =>
    let original := (cell f t i).bytes src
    let row := old[i]!
    if row.1 == 0x70000035 then
      (f.put original f.dynamic 0 .value ((row.2+256^f.word-f.dynamic.size)%256^f.word)).toOption.getD {}
    else original

theorem fieldAt (f : Format) (b : ByteArray) (s : Span) (len : s.len = f.dynamic.size) (k : Slot) :
    f.field b f.dynamic s.pos k = f.field (s.bytes b) f.dynamic 0 k := by
  have read := fieldExtract f b f.dynamic s.pos s.len 0 k (by simp [len])
  simpa only [Nat.add_zero] using read

private def hasWord (ws : Words) (word : Span × ByteArray) := ws.any fun w => decide (w=word)
private theorem memberOfWord {word : Span × ByteArray} (h : hasWord ws word = true) : word ∈ ws := by
  obtain ⟨w,mem,eq⟩ := List.any_eq_true.mp h
  exact (of_decide_eq_true eq) ▸ mem

def originalTape (src : ByteArray) (ws : Words) (f : Format) (t : Span) (old : Array (Nat × Nat))
    (lic : Licensed src ws []) : Except String (PLift (f.rows (emit src ws) t = .ok (ordered f old))) := do
  let expected := ordered f old
  let ⟨shape⟩ ← demand (t.within src.size = true ∧ t.len % f.dynamic.size = 0 ∧ expected.size < t.len/f.dynamic.size)
    "no complete decoder window"
  let ⟨assigned⟩ ← demand (∀ i : Fin expected.size, hasWord ws (cell f t i, record src f t old i) = true)
    "source record absent from write schedule"
  let ⟨source⟩ ← demand (∀ i : Fin expected.size, expected[i].1 ≠ 0 ∧
    f.field (record src f t old i) f.dynamic 0 .tag = expected[i].1 ∧
    f.field (record src f t old i) f.dynamic 0 .value = expected[i].2)
    "source record or moved relative operand disagrees"
  let null := cell f t expected.size
  let ⟨frame⟩ ← demand (Licensed src ws [null]) "terminator protected by another write"
  let ⟨stop⟩ ← demand (f.field (null.bytes src) f.dynamic 0 .tag = 0) "nonzero original terminator"
  have get (i : Fin expected.size) (k : Slot) :
      f.field (emit src ws) f.dynamic (cell f t i).pos k = f.field (record src f t old i) f.dynamic 0 k := by
    rw [fieldAt f _ (cell f t i) rfl,emit_word lic (memberOfWord (assigned i))]
  have last : f.field (emit src ws) f.dynamic null.pos .tag = 0 := by
    rw [fieldAt f _ null rfl,emit_read frame (List.mem_singleton_self _)]; exact stop
  return ⟨CompactProof.decode_rows _ _ _ _ (by simpa using shape.1) shape.2.1 shape.2.2
    (fun i => ⟨(source i).1,(get i .tag).trans (source i).2.1,(get i .value).trans (source i).2.2⟩) last⟩
#print axioms originalTape
end Patchelf.Elf.ClassView.DebugCapacityProof
