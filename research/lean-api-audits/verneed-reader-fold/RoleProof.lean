import Patchelf.Elf.PathVersionNeeds
namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded
def readChainAll (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List Entry) := do
  let mut va := start
  let mut pending := []
  for _ in [:bs.size/16+1] do
    need (va % 4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED address"
    let header ← v.runtimeOrigin (some layers) bs va 16
    let pos := header.pos
    let site : Site := ⟨true,⟨pos+4,4⟩,pool,pool⟩
    let some name := pool.lookup (v.format.read bs (pos+4) 4) | throw "invalid mapped VERNEED provider"
    let (req,reads) ← (StoredNeeded.requirement v.format ⟨pos,bs.size-pos⟩ site).run bs
    need (reads.all fun slice => slice.pos ≥ pos &&
      (v.runtimeOrigin (some layers) bs (va+(slice.pos-pos)) slice.len).toOption == some slice)
      "unsupported mapped VERNEED auxiliary backing"
    let spans := ⟨va,16⟩ :: reads.map fun r => ⟨va+(r.pos-pos),r.len⟩
    pending := ⟨site,name,spans,req⟩ :: pending
    let next := v.format.read bs (pos+12) 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

def atRowsAll (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (pool : ByteArray) : Except String (List Entry) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  readChainAll v bs layers ⟨pool⟩ start


private theorem all_step (xs : List α) (p : α → Bool) (err : String) :
    (do for x in xs do need (p x) err : Except String Unit) = need (xs.all p) err := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p x <;> simp [need, hx] at ih ⊢
    · rfl
    · exact ih
theorem readChain_all_eq : readChainAll = readChain := by
  funext v bs layers pool start
  unfold readChainAll readChain
  simp only [← all_step,bind_assoc, pure_bind]
  rfl
theorem atRows_all_eq : atRowsAll = atRows := by
  unfold atRowsAll atRows
  rw [readChain_all_eq]
  rfl
end Patchelf.Elf.MappedRequirements
