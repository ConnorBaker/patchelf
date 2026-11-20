module
public import Patchelf.Elf.StoredRunpathReader
public import Patchelf.Elf.RuntimeNameCounts
@[expose] public section
namespace Patchelf.Elf.ClassView

abbrev DeclaredSymbolNames := Array (Array (Option ByteArray))
abbrev PathSymbolNames := DeclaredSymbolNames × List (Nat × List DeclaredSymbolNames)
abbrev PathStrings := Array (Nat × Option ByteArray)

/-- Registered ABI string-valued DYNAMIC tags, independent of numeric addresses,
sizes, flags and counts. This includes GNU/Solaris configuration and audit names. -/
def pathStringTag (tag : Nat) : Bool :=
  [1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].contains tag

/-- Path errors remain explicit optional texts: removal need not read the old
path. Retained NEEDED/SONAME texts must already be readable. -/
def pathRoleStrings (pool : ByteArray) (rows : Array (Nat × Nat)) : Except String PathStrings := do
  let mut refs := #[]
  for (tag,index) in rows do
    if pathStringTag tag then
      let text := (StringTable.mk pool).lookup index
      need (text.isSome || tag == 15 || tag == 29) "invalid retained dynamic string"
      refs := refs.push (tag,text)
  return refs

def PathStrings.withoutPaths (refs : PathStrings) : PathStrings :=
  refs.filter (fun r => r.1 != 15 && r.1 != 29)

/-- Coordinates are source acquisition resources, not returned string meaning.
For runtime roles, extent is virtual and layers supplies its actual page image. -/
structure PathNameRole where
  extent : Span
  phtOrigin : Nat
  layers : List LoadPages
  rows : Array (Nat × Nat)
  pool : ByteArray
  symbols : DeclaredSymbolNames
  strings : PathStrings
  uses : Array (Nat × Nat × Nat) := #[]

structure PathNameSource where
  view : View
  symbols : DeclaredSymbolNames
  linked : Array PathNameRole
  worlds : List (Nat × List PathNameRole)

structure PathNameMeaning where
  symbols : PathSymbolNames
  linked : Array PathStrings
  worlds : List (Nat × List PathStrings)
  deriving BEq, Repr

def PathNameSource.meaning (source : PathNameSource) : PathNameMeaning :=
  ⟨(source.symbols,source.worlds.map fun (page,roles) => (page,roles.map (·.symbols))),
    source.linked.map (·.strings),source.worlds.map fun (page,roles) => (page,roles.map (·.strings))⟩

def PathNameMeaning.withoutPaths (m : PathNameMeaning) : PathNameMeaning :=
  ⟨m.symbols,m.linked.map (fun refs => PathStrings.withoutPaths refs),
    m.worlds.map (fun (page,roles) => (page,roles.map (fun refs => PathStrings.withoutPaths refs)))⟩

def pathNameSource (src : ByteArray) : Except String (Option PathNameSource) := do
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

def pathNameRoles (src : ByteArray) : Except String (Option PathNameMeaning) :=
  (Option.map PathNameSource.meaning) <$> pathNameSource src

def pathSymbolNames (src : ByteArray) : Except String (Option PathSymbolNames) :=
  (Option.map (·.symbols)) <$> pathNameRoles src

end Patchelf.Elf.ClassView
