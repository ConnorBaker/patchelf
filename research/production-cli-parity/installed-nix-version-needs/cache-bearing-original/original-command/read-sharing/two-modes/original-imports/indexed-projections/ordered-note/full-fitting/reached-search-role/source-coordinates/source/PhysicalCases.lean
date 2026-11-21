import RoleAdmission
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop ResolutionCache.Projection
open Patchelf.Research Soname PathPublication SearchRole RoleOutcome CacheRoles
private def word64 (x : Nat) : ByteArray := ⟨(word 8 x).toArray⟩
private def check (force : Bool) (ext : Nat) (alias wrong rebind : Bool) : Except String Bool := do
  let fmt : Format := ⟨true,false⟩
  let view : View := ⟨fmt,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
  let oldTag := if force then 29 else 15
  let text := "new".toUTF8
  let index := if alias then 1 else 5
  let table : Span := ⟨0,48⟩
  let pool : Span := ⟨48,11⟩
  let src := word64 oldTag ++ word64 0 ++ word64 ext ++ word64 index ++ word64 0 ++ word64 0
    ++ "old".toUTF8.push 0 ++ "xy".toUTF8.push 0 ++ text.push 0
  let xs : Words := []
  let ys : Words := [(⟨0,8⟩,word64 (if wrong then oldTag else modeTag force)),
    (⟨8,8⟩,word64 (if rebind then 7 else 0)),(⟨48,2⟩,"ne".toUTF8),(⟨50,2⟩,"w".toUTF8.push 0)]
  let capture (ws : Words) : Except String ((r : Rows) × (p : ByteArray) × SourceCoordinate src ws fmt r p) := do
    let ⟨rows,cells⟩ ← marked (qualifyFields fmt src ws table 2)
    let ⟨bytes,hp⟩ ← originalSpan src ws pool
    let origin : SourceCoordinate src ws fmt rows.val bytes := ⟨table,2,pool,⟨rows,cells,rfl⟩,hp⟩
    return (⟨rows.val,bytes,origin⟩ : (r : Rows) × (p : ByteArray) × SourceCoordinate src ws fmt r p)
  let ⟨r,p,a⟩ ← capture xs
  let ⟨s,q,b⟩ ← capture ys
  let ⟨x,rx⟩ ← marked (pathRoleStrings p r)
  let ⟨y,ry⟩ ← marked (pathRoleStrings q s)
  let ⟨ly⟩ ← demand (Licensed src ys []) "invalid trial assignments"
  let _ ← physicalJudge force src text xs ys view ly r p x s q y a b rx ry
  return true

def main : IO Unit := do
  for flag in [false,true] do
    for tag in [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff] do
      for (a,w,r,expected) in [(false,false,false,.ok true),(true,false,false,.error "incorrect projected string reference"),
          (false,true,false,.error "fitting changed a retained DYNAMIC row"),(false,false,true,.error "fitting changed a retained DYNAMIC row")] do
        let actual := check flag tag a w r
        unless actual == expected do throw (IO.userError s!"{flag} {tag} {repr actual}")
        IO.println s!"{flag} {tag} {a}/{w}/{r} {repr actual}"
