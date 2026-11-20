module
public import Patchelf.Elf.RuntimePathStop
public import Patchelf.Elf.PathSymbolNames

@[expose] public section
namespace Patchelf.Elf.ClassView.MappedPathStop
open StoredNeeded StoredRunpath RuntimePathStop

/-- Physical fields requested by every declaration before any of them is edited. -/
structure Plan where
  format : Format
  cells : List (Span × Nat)
  frame : List Span

def prepare (src : ByteArray) (source : PathNameSource) : Except String Plan := do
  let original ← RuntimePathStop.read src
  let v := original.head.v
  let f := v.format
  let mut cells := original.cells
  let mut reads := original.frame src
  for (_,roles) in source.worlds do
    for role in roles do
      let table ← v.runtimeOrigin (some role.layers) src role.extent.pos ((role.rows.size+1)*f.dynamic.size)
      let poolAddr ← dynamicValue role.rows 5 "ambiguous runtime string table" "missing runtime string table"
      let pool ← v.runtimeOrigin (some role.layers) src poolAddr role.pool.size
      reads := ⟨role.phtOrigin,v.pht.len⟩ :: pool :: reads
      cells := cells ++ RuntimePathStop.survivorCells role.rows.toList
        (fun i key => f.dynamic.locate key (table.pos+i*f.dynamic.size))
  return ⟨f,cells.eraseDups,reads.eraseDups⟩

def Plan.writes (p : Plan) (src : ByteArray) := RuntimePathStop.changedWords p.format src p.cells
def Plan.reads (p : Plan) (src : ByteArray) := p.frame ++ p.cells.filterMap fun (s,n) =>
  if scalarAt p.format src s == n then some s else none

def remove (src : ByteArray) (source : PathNameSource) : Except String ByteArray := do
  let p ← prepare src source
  DynamicRows.write src (p.writes src) (p.reads src)

theorem remove_of_source (acquired : pathNameSource src = .ok (some source))
    (plan : prepare src source = .ok p)
    (license : Licensed src (p.writes src) (p.reads src)) :
    (do let some roles ← pathNameSource src | throw "missing AArch64 roles"
        remove src roles) = .ok (emit src (p.writes src)) := by
  simp [remove, acquired, plan, DynamicRows.write, license, Bind.bind, Except.bind, pure, Except.pure]

end Patchelf.Elf.ClassView.MappedPathStop
