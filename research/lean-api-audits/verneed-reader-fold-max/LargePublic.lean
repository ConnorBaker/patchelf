import RangeAux
namespace Patchelf.Elf.MappedRequirements
open ClassView StoredNeeded
def loopAux (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start n : Nat) : Except String (List Auxiliary × List Span) := do
  let (_,as,rs) ← forIn [:n] (start,[],[]) fun i (va,as,rs) => do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let (a,next) ← StoredNeeded.auxiliary v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
    return .yield (va+next,a::as,⟨va,16⟩::rs)
  return (as.reverse,rs.reverse)

theorem loopAux_eq : loopAux = auxiliaryValues := by
  rw [← rangeAux_eq]
  funext v bs ls pool va n
  unfold loopAux rangeAux advance step finish
  simp only [bind_assoc]
  rfl
def readFolded (v : View) (bs : ByteArray) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List DemandEntry) := do
  let mut va := start
  let mut pending := []
  for _ in [:bs.size/16+1] do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED address"
    let raw ← v.runtimeBytes (some layers) bs va 16
    let code := v.format.read raw 4 4
    let some name := pool.lookup code | throw "invalid mapped VERNEED provider"
    let off := v.format.read raw 8 4
    let (rev,count) ← StoredNeeded.descriptor v.format (raw.extract 0 4) off bs.size
    let (aux,reads) ← loopAux v bs layers pool (va+off) count
    pending := ⟨va,code,name,(rev,aux),⟨va,16⟩::reads⟩ :: pending
    let next := v.format.read raw 12 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

def demandRowsFolded (v : View) (bs : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) (pool : ByteArray) : Except String (List DemandEntry) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  readFolded v bs layers ⟨pool⟩ start

theorem readFolded_eq : readFolded = readDemandChain := by
  unfold readFolded readDemandChain
  rw [loopAux_eq]
  rfl
theorem demandRowsFolded_eq : demandRowsFolded = demandRows := by
  unfold demandRowsFolded demandRows
  rw [readFolded_eq]
  rfl
#print axioms demandRowsFolded_eq
end Patchelf.Elf.MappedRequirements
