import RoleSites
import NameCore
open Patchelf.Elf ClassView
namespace FixedOrigin.GrowingNames
def coreWith (decode : Format → ByteArray → ByteArray → E (Array (Option ByteArray))) (v : View) (f : Format) (size : Nat) (read : Reads) : E (Option PathNameSource) := do
  let mut symbols := #[]
  let mut linked := #[]
  for sec in v.sections do
    if sec.kind == 11 || sec.kind == 6 then
      let some pool := v.sections[sec.link]? | throw "missing linked string table"
      need (sec.file.within size && pool.file.within size) "name source outside file"
      let bytes ← read.slice pool.file
      if sec.kind == 11 then
        symbols := symbols.push (← decode f (← read.slice sec.file) bytes)
      else
        let rows ← read.rows ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
        linked := linked.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,#[]⟩
  let mut worlds := []
  if v.segments.any (·.kind == 2) then
    for (page,origins) in
        (← read.worlds) do
      let mut roles := []
      for (layers,origin) in origins do
        let (addr,rows) ← read.dynamic layers origin
        let some extent ← read.extent origin | throw "missing runtime DYNAMIC extent"
        let (_,pool) ← read.pool layers rows
        let mut declared := #[]
        let mut uses := #[]
        if rows.any (fun row => row.1 == 6) then
          let symAddr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
          let counts ← read.counts layers rows
          uses := counts.uses
          let bounds := [counts.sysvDeclared,counts.sysvExports,counts.gnuExports,some counts.rela,some counts.jmprel]
          if bounds.any (fun n => n.any (· > 0)) then
            need ((← dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == f.symbol.size)
              "runtime symbol stride differs"
          for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == symAddr) do
            declared := declared.push (← decode f
              (← read.bytes layers symAddr sym.file.len) pool)
          for count in bounds do
            if let some n := count then
              declared := declared.push (← decode f
                (← read.bytes layers symAddr (n*f.symbol.size)) pool)
        roles := roles ++ [⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,← pathRoleStrings pool rows,uses⟩]
      worlds := worlds ++ [(page,roles)]
  return some ⟨v,symbols,linked,worlds⟩

theorem core_with (v f size read) : coreWith StoredRunpath.names v f size read=core v f size read := rfl
end FixedOrigin.GrowingNames
