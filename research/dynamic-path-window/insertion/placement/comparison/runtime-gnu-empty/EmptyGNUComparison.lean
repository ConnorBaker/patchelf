import RuntimeEmptyGNU
import SelectedHash

namespace ElfDenotation.RuntimeEmptyGNU

/-- Full-array client on its admitted domain. A physically present first bucket is required. -/
theorem full_query (obs : SelectedHash.Observation) (present : obs.gnu = some payload)
    (nb : payload.header.buckets = 1) (nw : payload.header.bloomCount = 1)
    (zero : payload.buckets[0]? = some 0) (context query) :
    SelectedHash.gnuQuery obs context query = some (.ok []) := by
  simp only [SelectedHash.gnuQuery,present,Option.map_some]
  exact congrArg some (empty_lookup _ _ _ _ (by simp [SelectedHash.gnuTable,nb])
    (by simp [SelectedHash.gnuTable,nw]) (by simp [SelectedHash.gnuTable,zero]))

/-- The independently evaluated full reader supplies the proof for every external name/context. -/
def compare (src : Growth.Buffer) :
    Except String { obs : SelectedHash.Observation //
      ∀ context query, SelectedHash.gnuQuery obs context query = some (observe src) } := do
  let obs ← SelectedHash.observe src
  let some p := obs.gnu | throw "missing full GNU capture"
  if fields : obs.gnu = some p ∧ p.header.buckets = 1 ∧ p.header.bloomCount = 1 ∧
      p.buckets[0]? = some 0 then
    if empty : observe src = .ok [] then
      return ⟨obs, fun ctx q => empty ▸ full_query obs fields.1 fields.2.1
        fields.2.2.1 fields.2.2.2 ctx q⟩
  throw "full and projected observations outside comparison profile"

/-- Once the unique bucket is nonzero, a completion can return an actual candidate. -/
example : (SymbolHash.GNU.mk 2 1 1 1 0 (fun _ => 0xffffffffffffffff)
    (fun _ => 1) (fun _ => SymbolHash.gnuHash [] ||| 1)).lookup
    (fun _ => []) (fun _ => true) [] = .ok [1] := by decide

end ElfDenotation.RuntimeEmptyGNU
