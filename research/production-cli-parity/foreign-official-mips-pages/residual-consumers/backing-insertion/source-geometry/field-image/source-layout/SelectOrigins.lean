import SourceLayout
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
private def one (xs : Array Nat) : Except String Nat :=
  match xs with | #[x] => .ok x | _ => .error "source pool LOAD cardinality"
def elect (src : ByteArray) : Except String Origins := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let di ← uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC"
  let o : Origins := ⟨v,dyn,pool,ds,di,0,0,0,0⟩
  let load ← one (o.loads src)
  let ids := o.ids src
  let tag := fun i => o.row src i .tag
  let path ← uniqueIndex ids (fun i => tag i==15 || tag i==29) "source string row"
  let tab ← uniqueIndex ids (fun i => tag i==5) "DT_STRTAB"
  let size ← uniqueIndex ids (fun i => tag i==10) "DT_STRSZ"
  return {o with load:=load,pathRow:=path,tableRow:=tab,sizeRow:=size}
end Patchelf.Research.Growth
