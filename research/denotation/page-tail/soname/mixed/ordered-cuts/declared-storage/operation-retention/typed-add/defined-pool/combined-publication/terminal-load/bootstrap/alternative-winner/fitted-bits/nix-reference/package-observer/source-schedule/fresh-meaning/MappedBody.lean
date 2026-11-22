import Patchelf.Elf.PathSymbolNames
open Patchelf Elf ClassView
namespace StoredMeaning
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
end StoredMeaning
