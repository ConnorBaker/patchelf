import Operational
namespace Patchelf.Research.SourceStage
open Elf Elf.ClassView

/-- Recover the original section and program occurrences used by ordinary path insertion. -/
def readOrdinary (src : ByteArray) : Except String Input := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let di ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let refs ← v.dynamicStrings src
  let prog := fun i => v.format.field src v.format.program (v.phBase i)
  let #[load] := v.segments.zipIdx.filterMap (fun (p,i) =>
    if p.kind == 1 && pool.addr ≥ prog i .address &&
        pool.addr + pool.file.len ≤ prog i .address + p.file.len &&
        p.file.pos + pool.addr == pool.file.pos + prog i .address then some i else none)
    | throw "ambiguous mapping of dynamic string pool"
  let a : Input := ⟨v,dyn,pool,ds,di,load,0,0,refs⟩
  let row := fun i => v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .tag
  let ids := a.ids src
  let strtab ← uniqueIndex ids (fun i => row i == 5) "DT_STRTAB"
  let strsz ← uniqueIndex ids (fun i => row i == 10) "DT_STRSZ"
  return {a with strtab,strsz}
end Patchelf.Research.SourceStage
