import Patchelf.Elf.PathSymbolNames
namespace Patchelf.Elf.ClassView
namespace PathNameRead
abbrev E := Except String
abbrev State := MProd (Array PathNameRole) DeclaredSymbolNames
def sectionArea (s : ClassView.Section) (f : Format) : Span := ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩

def sectionStep (v : View) (f : Format) (data : ByteArray) (sec : ClassView.Section) (st : State) : E (ForInStep State) := do
  if sec.kind == 11 || sec.kind == 6 then
    let some pool := v.sections[sec.link]? | throw "missing linked string table"
    need (sec.file.within data.size && pool.file.within data.size) "name source outside file"
    let bytes := pool.file.bytes data
    if sec.kind == 11 then
      return .yield ⟨st.1,st.2.push (← StoredRunpath.names f (sec.file.bytes data) bytes)⟩
    else
      let rows ← f.rows data (sectionArea sec f)
      return .yield ⟨st.1.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,#[]⟩,st.2⟩
  return .yield st

def linked (v : View) (f : Format) (data : ByteArray) : E State :=
  forIn v.sections ⟨#[],#[]⟩ (sectionStep v f data)

abbrev Rows := Array (Nat × Nat)
abbrev NameGroup := Array (Option ByteArray)
def bounds (c : RuntimeNameCounts64) := [c.sysvDeclared,c.sysvExports,c.gnuExports,some c.rela,some c.jmprel]
def groupLoop (v : View) (f : Format) (symAddr : Nat) (c : RuntimeNameCounts64)
    (read : Nat → Except String NameGroup) : Except String DeclaredSymbolNames := do
  let mut declared := #[]
  for sym in v.sections.filter (fun s => s.kind == 11 && s.addr == symAddr) do
    declared := declared.push (← read sym.file.len)
  for count in bounds c do
    if let some n := count then declared := declared.push (←read (n*f.symbol.size))
  return declared

def groupRead (v : View) (f : Format) (b : ByteArray) (ls : List LoadPages)
    (a : Nat) (pool : ByteArray) (n : Nat) := do
  StoredRunpath.names f (← v.runtimeBytes (some ls) b a n) pool

def roleGroups (v : View) (f : Format) (b : ByteArray) (ls : List LoadPages)
    (rows : Rows) (pool : ByteArray) : Except String (DeclaredSymbolNames × Array (Nat × Nat × Nat)) := do
  if rows.any (fun row => row.1 == 6) then
    let symAddr ← dynamicValue rows 6 "ambiguous runtime symbols" "missing runtime symbols"
    let counts ← v.runtimeNameCounts64 b ls rows
    if (bounds counts).any (fun n => n.any (· > 0)) then
      need ((←dynamicValue rows 11 "ambiguous runtime symbol stride" "missing runtime symbol stride") == f.symbol.size)
        "runtime symbol stride differs"
    let declared ← groupLoop v f symAddr counts (groupRead v f b ls symAddr pool)
    return (declared,counts.uses)
  return (#[],#[])

def mappedRole (v : View) (f : Format) (b : ByteArray) (layers : List LoadPages) (origin : Nat) :
    Except String PathNameRole := do
  let (addr,rows) ← v.mappedDynamic b layers origin
  let some extent := (v.dynamicExtents b origin)[0]? | throw "missing runtime DYNAMIC extent"
  let (_,pool) ← v.mappedPool b layers rows
  let (declared,uses) ← roleGroups v f b layers rows pool
  let strings ← pathRoleStrings pool rows
  return ⟨⟨addr,extent.len⟩,origin,layers,rows,pool,declared,strings,uses⟩

def elections (use : ProgramTableUse) (v : View) (f : Format) (b : ByteArray) :=
  activeWorlds v (fun i => f.field b f.program (v.phBase i)) use
def inWorld (v : View) (f : Format) (b : ByteArray) (one : Nat × List (List LoadPages × Nat)) : E (Nat × List PathNameRole) := do
  let roles ← one.2.mapM fun (ls,n) => mappedRole v f b ls n
  return (one.1,roles)
def readWorlds (use : ProgramTableUse) (v : View) (f : Format) (b : ByteArray) : E (List (Nat × List PathNameRole)) := do
  if v.segments.any (·.kind == 2) then
    (← elections use v f b).mapM (inWorld v f b)
  else pure []
def fields (use : ProgramTableUse) (v : View) (f : Format) (b : ByteArray) : E (Option PathNameSource) := do
  let sections ← linked v f b
  let worlds ← readWorlds use v f b
  return some ⟨v,sections.2,sections.1,worlds⟩

def excluded (f : Format) (bs : ByteArray) : Bool :=
  !(f.wide && !f.msb) || bs.size < f.header.size ||
    f.field bs f.header 0 .machine != 183 || f.field bs f.header 0 .kind != 3
end PathNameRead

def factoredPathNameSourceFor (use : ProgramTableUse) (src : ByteArray) : Except String (Option PathNameSource) := do
  let f ← match identify (src.extract 0 16) with
    | .error _ => return none
    | .ok f => pure f
  if PathNameRead.excluded f src then return none
  let v ← view src
  PathNameRead.fields use v f src
end Patchelf.Elf.ClassView
