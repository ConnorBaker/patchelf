module
public import Patchelf.Elf.StoredRunpathReader
public import Patchelf.Elf.ClassCacheNotes
@[expose] public section
namespace Patchelf.Elf.ClassView

abbrev DeclaredSymbolNames := Array (Array (Option ByteArray))
abbrev PathSymbolNames := DeclaredSymbolNames × List (Nat × List DeclaredSymbolNames)

/-- Section and loader declarations independently select the bytes supplying names.
Coordinates are acquisition resources, rather than part of the returned meaning. -/
def pathSymbolNames (src : ByteArray) : Except String (Option PathSymbolNames) := do
  let f ← match identify (src.extract 0 16) with
    | .error _ => return none
    | .ok f => pure f
  if !(f.wide && !f.msb) || src.size < f.header.size ||
      f.field src f.header 0 .machine != 183 || f.field src f.header 0 .kind != 3 then
    return none
  let v ← view src
  let mut linked := #[]
  for sym in v.sections do
    if sym.kind == 11 then
      let some pool := v.sections[sym.link]? | throw "missing symbol string table"
      unless sym.file.pos + sym.file.len ≤ src.size &&
          pool.file.pos + pool.file.len ≤ src.size do
        throw "symbol name source outside file"
      linked := linked.push (← StoredRunpath.names f (sym.file.bytes src) (pool.file.bytes src))
  let mut worlds := []
  if v.segments.any (·.kind == 2) then
    for (page,layers,origins) in
        (← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both) do
      let mut roles := []
      for origin in origins do
        let (_,rows) ← v.mappedDynamic src layers origin
        let mut declared := #[]
        if rows.any (fun row => row.1 == 6) then
          let addr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
          let symbols := v.sections.filter (fun s => s.kind == 11 && s.addr == addr)
          if !symbols.isEmpty then
            let (_,pool) ← v.mappedPool src layers rows
            for sym in symbols do
              let table ← v.runtimeBytes (some layers) src addr sym.file.len
              declared := declared.push (← StoredRunpath.names f table pool)
        roles := roles ++ [declared]
      worlds := worlds ++ [(page,roles)]
  return some (linked,worlds)

end Patchelf.Elf.ClassView
