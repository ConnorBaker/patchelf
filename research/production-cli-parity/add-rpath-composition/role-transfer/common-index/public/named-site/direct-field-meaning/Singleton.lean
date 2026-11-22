module
public import Patchelf.CLI.Flags
@[expose] public section
open Patchelf Elf CLI ClassView StoredNeeded MappedPathSet
namespace DirectField

/-- Adjacent physical read intervals can be checked with one extraction. -/
def hold (xs : List Span) (s : Span) : List Span :=
  match xs with
  | a::as => if a.pos+a.len == s.pos then ⟨a.pos,a.len+s.len⟩::as else s::xs
  | [] => [s]

/-- For exactly one path, no nonpath row is moved. Resolve each actual backing once;
the first NULL contributes its tag width to the retained bytes. -/
def pathsFor (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool) (tag : Nat) :
    Except String (Array PathIndex × Words × List Span) := do
  let f := v.format
  let #[((old,code),i)] := r.rows.zipIdx.filter (fun x => pathTag x.1.1)
    | throw "expected one original path row"
  let stride := f.dynamic.size
  need (r.extent.len % stride == 0 && (r.rows.size+1)*stride ≤ r.extent.len) "incomplete path table"
  let row := fun k => if linked then pure ⟨r.extent.pos+k*stride,stride⟩ else
    v.runtimeOrigin (some r.layers) src (r.extent.pos+k*stride) stride
  let cells ← (List.range (r.rows.size+1)).mapM row
  let some path := cells[i]? | throw "original path index outside table"
  let tg := f.dynamic.locate .tag path.pos
  let val := f.dynamic.locate .value path.pos
  let mut reads := []
  for (cell,j) in cells.zipIdx do
    if j == i then
      if old==tag then reads := hold reads tg
    else if j == r.rows.size then
      let stop := f.dynamic.locate .tag cell.pos
      need (stop.bytes src == encode f stop.len 0) "expected original first NULL tag"
      reads := hold reads stop
    else reads := hold reads cell
  return (#[⟨val,⟨r.pool⟩,code,none⟩],if old==tag then [] else [(tg,encode f tg.len tag)],reads)
end DirectField
