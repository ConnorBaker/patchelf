import Fit
import Patchelf.Elf.Adapter
import Patchelf.Elf.Parser
import Patchelf.Elf.Ops.ReplacePath

namespace PackageRpath.Fitting
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Action Stored

/-- The ordinary source qualifier licenses a particular interval of its named pool.
    Identify that interval and tag cell with the two file readers used by the fitting action. -/
def ownership (r : Rights src [] old linked) (w : ByteArray) : Except String Unit := do
  let parsed ← (parse src).mapError fun _ => "cannot parse named source"
  let e := parsed.elf
  let v ← (Adapter.ofElfFile e).mapError fun _ => "unsupported named source"
  let some ds := e.dynamic | throw "missing named DYNAMIC"
  let [(row,j)] := ds.toList.zipIdx.filter (·.1.isRpathish) | throw "requires one named path"
  let some ((lo,hi),none) := exclusiveSlotAt? src e v row none (some w) |
    throw "source path is shared, capped, or lacks an exclusive slot"
  let some d := e.dynamicIdx.bind (e.sections[·]?) | throw "missing named DYNAMIC section"
  let some p := e.dynstrIdx.bind (e.sections[·]?) | throw "missing named string section"
  let pool : Span := ⟨p.offset.val,p.encodedSize⟩
  let some text := (StringTable.mk (r.pool.bytes src)).lookup lo | throw "no source spelling"
  unless r.pool == pool && r.head.pool.file == pool &&
      r.head.dyn.file.pos == d.offset.val && r.head.runtime.pos == d.offset.val &&
      r.head.field j .tag == ⟨d.offset.val+j*Layout.dynEntrySize,8⟩ &&
      r.rows.zipIdx.filter (fun x => path x.1) == [((row.tag.encodeU64.toNat,lo),j)] &&
      row.value.toNat == lo && hi == lo+text.size do
    throw "exclusive slot and package owners differ"
  let some sym := e.dynsymIdx.bind (e.sections[·]?) | throw "missing declared dynamic symbols"
  let .dynsym symbols := sym.content | throw "invalid dynamic symbols"
  let rows := r.rows.toArray
  let addr ← dynamicValue rows 6 "ambiguous symbol address" "missing symbol address"
  let stride ← dynamicValue rows 11 "ambiguous symbol stride" "missing symbol stride"
  unless addr == sym.addr.val && stride == r.head.v.format.symbol.size &&
      sym.encodedSize == symbols.size*stride do throw "declared symbol geometry differs"
  for layers in ← checkedPages r.head.v r.head.program do
    unless pageOrigin layers ⟨d.addr.val,d.encodedSize⟩ == some d.offset.val &&
        pageOrigin layers ⟨p.addr.val,p.encodedSize⟩ == some p.offset.val &&
        pageOrigin layers ⟨addr,sym.encodedSize⟩ == some sym.offset.val do
      throw "mapped symbol, string, or DYNAMIC owner differs"
    let counts ← r.head.v.runtimeNameCounts64 src layers rows
    unless [counts.sysvDeclared,counts.sysvExports,counts.gnuExports,some counts.rela,some counts.jmprel].all
      (fun count => count.getD 0 ≤ symbols.size) do throw "runtime symbol demand exceeds declared table"


def guarded (src w : ByteArray) (keep : List Span := []) : Except String {out // Effect src w out keep} := do
  let ⟨(),_,_,r⟩ ← original src
  ownership r w
  use r w keep

theorem guarded_of_original (r : Rights src [] old linked)
    (h : original src = .ok ⟨(),old,linked,r⟩) (owned : ownership r w = .ok ()) :
    guarded src w keep = construct src w keep := by
  simp [guarded,construct,h,owned,Bind.bind,Except.bind]

end PackageRpath.Fitting
