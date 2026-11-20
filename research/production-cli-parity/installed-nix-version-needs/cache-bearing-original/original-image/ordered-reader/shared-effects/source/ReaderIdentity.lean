import Patchelf.Elf.PathSymbolNames
namespace Patchelf.Elf.ClassView
def originalPathReader (src : ByteArray) : Except String (Option PathNameSource) := do
  let f ← match identify (src.extract 0 16) with
    | .error _ => return none
    | .ok f => pure f
  if !(f.wide && !f.msb) || src.size < f.header.size ||
      f.field src f.header 0 .machine != 183 || f.field src f.header 0 .kind != 3 then return none
  let v ← view src
  let mut symbols := #[]
  let mut linked := #[]
  for sec in v.sections do
    if sec.kind == 11 || sec.kind == 6 then
      let some pool := v.sections[sec.link]? | throw "missing linked string table"
      need (sec.file.within src.size && pool.file.within src.size) "name source outside file"
      let bytes := pool.file.bytes src
      if sec.kind == 11 then
        symbols := symbols.push (← StoredRunpath.names f (sec.file.bytes src) bytes)
      else
        let rows ← f.rows src ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
        linked := linked.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,#[]⟩
  let mut worlds := []
  if v.segments.any (·.kind == 2) then
    for (page,layers,origins) in
        (← phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both) do
      let mut roles := []
      for origin in origins do
        let (addr,rows) ← v.mappedDynamic src layers origin
        let extents := v.dynamicExtents src origin
        let some extent := extents[0]? | throw "missing runtime DYNAMIC extent"
        let (_,pool) ← v.mappedPool src layers rows
        let mut declared := #[]
        let mut uses := #[]
        if rows.any (fun row => row.1 == 6) then
          let symAddr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
          let counts ← v.runtimeNameCounts64 src layers rows
          uses := counts.uses
          let bounds := [counts.sysvDeclared,counts.sysvExports,counts.gnuExports,some counts.rela,some counts.jmprel]
          if bounds.any (fun n => n.any (· > 0)) then
            need ((← dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == f.symbol.size)
              "runtime symbol stride differs"
          for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == symAddr) do
            declared := declared.push (← StoredRunpath.names f
              (← v.runtimeBytes (some layers) src symAddr sym.file.len) pool)
          for count in bounds do
            if let some n := count then
              declared := declared.push (← StoredRunpath.names f
                (← v.runtimeBytes (some layers) src symAddr (n*f.symbol.size)) pool)
        roles := roles ++ [⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,← pathRoleStrings pool rows,uses⟩]
      worlds := worlds ++ [(page,roles)]
  return some ⟨v,symbols,linked,worlds⟩

attribute [local irreducible] view phtWorlds identify dynamicValue StoredRunpath.names pathRoleStrings View.runtimeNameCounts64 View.runtimeBytes View.mappedDynamic View.dynamicExtents View.mappedPool
theorem read_eq_original (bs : ByteArray) : pathNameSource bs = originalPathReader bs := by
  unfold pathNameSource originalPathReader
  congr 1
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.read_eq_original
