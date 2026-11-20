import NameCore
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames.SymbolTrace
abbrev N := Array (Option ByteArray)
structure Cell (f : Format) where
  table : ByteArray
  pool : ByteArray
  value : N
  seen : StoredRunpath.names f table pool = .ok value

def cell (f : Format) (table pool : ByteArray) : E (Cell f) :=
  match h : StoredRunpath.names f table pool with
  | .error e => .error e
  | .ok n => .ok ⟨table,pool,n,h⟩

structure Role (f : Format) (rd : Reads) where
  extent : Span
  origin : Nat
  layers : List LoadPages
  rows : Rows
  pool : ByteArray
  symbols : Array (Cell f)
  strings : PathStrings
  useCount : Option {c // rd.counts layers rows = .ok c}

def Role.value (r : Role f rd) : PathNameRole :=
  ⟨r.extent,r.origin,r.layers,r.rows,r.pool,r.symbols.map Cell.value,r.strings,(r.useCount.map (fun c => c.val.uses)).getD #[]⟩

structure Source (f : Format) (rd : Reads) where
  symbols : Array (Cell f)
  linked : Array (Role f rd)
  worlds : List (Nat × List (Role f rd))

def Source.value (v : View) (s : Source f rd) : PathNameSource :=
  ⟨v,s.symbols.map Cell.value,s.linked.map Role.value,s.worlds.map fun w => (w.1,w.2.map Role.value)⟩

def trace (v : View) (f : Format) (size : Nat) (read : Reads) : E (Option (Source f read)) := do
  let mut symbols := #[]
  let mut linked := #[]
  for sec in v.sections do
    if sec.kind == 11 || sec.kind == 6 then
      let some pool := v.sections[sec.link]? | throw "missing linked string table"
      need (sec.file.within size && pool.file.within size) "name source outside file"
      let bytes ← read.slice pool.file
      if sec.kind == 11 then
        symbols := symbols.push (← cell f (← read.slice sec.file) bytes)
      else
        let rows ← read.rows ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
        linked := linked.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,none⟩
  let mut worlds := []
  if v.segments.any (·.kind == 2) then
    for (page,layers,origins) in
        (← read.worlds) do
      let mut roles := []
      for origin in origins do
        let (addr,rows) ← read.dynamic layers origin
        let some extent ← read.extent origin | throw "missing runtime DYNAMIC extent"
        let (_,pool) ← read.pool layers rows
        let mut declared := #[]
        let mut selected : Option {c // read.counts layers rows = .ok c} := none
        if rows.any (fun row => row.1 == 6) then
          let symAddr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
          let ⟨counts,success⟩ ← StoredNeeded.marked (read.counts layers rows)
          selected := some ⟨counts,success⟩
          let bounds := [counts.sysvDeclared,counts.sysvExports,counts.gnuExports,some counts.rela,some counts.jmprel]
          if bounds.any (fun n => n.any (· > 0)) then
            need ((← dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == f.symbol.size)
              "runtime symbol stride differs"
          for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == symAddr) do
            declared := declared.push (← cell f
              (← read.bytes layers symAddr sym.file.len) pool)
          for count in bounds do
            if let some n := count then
              declared := declared.push (← cell f
                (← read.bytes layers symAddr (n*f.symbol.size)) pool)
        roles := roles ++ [⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,← pathRoleStrings pool rows,selected⟩]
      worlds := worlds ++ [(page,roles)]
  return some ⟨symbols,linked,worlds⟩

end FixedOrigin.GrowingNames.SymbolTrace
