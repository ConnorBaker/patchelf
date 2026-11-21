import ReachedJudge
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open Patchelf.Research MappedPathSet RoleOutcome
private def run (force : Bool) (text old fresh : ByteArray) (a b : Rows) : Except String Bool := do
  let x ← marked (pathRoleStrings old a)
  let y ← marked (pathRoleStrings fresh b)
  let _ ← reachedJudge force text a old x.val b fresh y.val x.property y.property
  return true

def main : IO Unit := do
  let base := "old".toUTF8.push 0 ++ "xy".toUTF8.push 0
  let text := "new".toUTF8
  let span : Span := ⟨0,base.size⟩
  let patch : Words := [(⟨0,2⟩,"ne".toUTF8),(⟨2,2⟩,"w".toUTF8.push 0)]
  let planned := window base patch span
  let check := fun (label : String) (r : Except String Bool) (expected : Option String) => do
    let actual := match r with | .ok true => none | .ok false => some "unexpected false" | .error msg => some msg
    unless actual = expected do throw (IO.userError s!"{label} {repr actual}")
    IO.println s!"{label} {repr actual}"
  for (force,tag) in [(true,29),(false,15)] do
    for ext in [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff] do
      let rows : Rows := #[(tag,0),(ext,4),(ext,5),(14,6),(ext,5)]
      let after := rows.map (SearchRole.retag force)
      check s!"{force} {ext} split, suffix, duplicate and named empty" (run force text base planned rows after) none
      let alias : Rows := #[(tag,0),(ext,1)]
      check s!"{force} {ext} conflicting alias" (run force text base planned alias (alias.map (SearchRole.retag force)))
        (some "incorrect projected string reference")
      check s!"{force} {ext} unchanged tag" (run force text base planned rows rows) (some "fitting changed a retained DYNAMIC row")
    let in0 : Rows := #[(tag,0),(1,1)]
    check "equal suffix alias" (run force "nld".toUTF8 base ("nld".toUTF8.push 0) in0 (in0.map (SearchRole.retag force))) none
    let one : Rows := #[(tag,0)]
    check "unreadable original path" (run force text ByteArray.empty planned one (one.map (SearchRole.retag force))) none
    let target : Rows := #[(SearchRole.modeTag force,4)]
    let twins := text.push 0 ++ text.push 0
    let obs := do
      let old ← pathRoleStrings base one
      let newReads ← pathRoleStrings twins target
      return RoleOutcome.left text force one old == RoleOutcome.right target newReads
    check "equal repeated spelling at another index has requested effect" obs none
    check "stationary judge declines different index" (run force text base twins one target)
      (some "fitting changed a retained DYNAMIC row")
