import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace Original
def i386Imports (src : ByteArray) : Except String (List (I386Startup × I386Uses)) := do
  let v ← ClassView.view src
  let some layers := v.i386Pages src | throw "missing i386 import mapping"
  (← v.i386ProgramRoles src layers).mapM fun origin => do
    let #[extent] := v.dynamicExtents src origin | throw "expected one runtime DYNAMIC"
    let rows ← v.activeRuntimeRows src extent.pos extent.len (some layers)
    let tables ← v.observeRelocationRows src (some layers) rows (fun f _ t _ => i386ImportUses f t) false
    let uses : Array ClassView.PathVersionNeeds.Use := tables.flatten
    let pool := (← v.mappedPool src layers rows).2
    let role : ClassView.PathNameRole := ⟨extent,origin,layers,rows,pool,#[],#[],uses⟩
    let demands ← ClassView.PathVersionNeeds.role src v role
    let startup := i386Startup demands
    if uses.isEmpty then return (startup, (Sum.inr #[] : I386Uses))
    let addr ← ClassView.dynamicValue rows 6 "ambiguous SYMTAB" "missing SYMTAB"
    let stride ← ClassView.dynamicValue rows 11 "ambiguous SYMENT" "missing SYMENT"
    ClassView.need (stride == v.format.symbol.size) "invalid i386 SYMENT"
    let count := uses.foldl (fun n u => max n (u.2.2+1)) 0
    ClassView.need (count*stride ≤ src.size) "unbacked i386 symbol prefix"
    let table ← v.runtimeBytes (some layers) src addr (count*stride)
    let names ← ClassView.StoredRunpath.names v.format table pool
    if !(rows.any (·.1 == 0x6ffffff0)) then
      ClassView.need (demands.isEmpty && !(rows.any (·.1 == 0x6ffffffc))) "unsupported partial i386 version tables"
      let plain := uses.map fun u =>
        let pos := u.2.2*stride
        (u,names[u.2.2]?.join,table.extract pos (pos+stride))
      return (startup,Sum.inl plain)
    return (startup,Sum.inr (← ClassView.PathVersionNeeds.roleImports src v {role with symbols := #[names]} demands))

theorem imports_eq (src : ByteArray) : i386Imports src = CLI.i386Imports src := rfl
end Original
#print axioms Original.imports_eq
