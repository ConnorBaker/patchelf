import RoleSysv
open Patchelf.Elf.ClassView
def oneSource (role : SymbolQueryRole) : Bool :=
  role.names.size == 2 && role.refs.size == 2 &&
    role.names[0]? == some none && !role.eligible 0

/-- Original-only acceptance. Runtime original lookup is a proved premise;
selected linked lookup may originally be absent. -/
def qualify (role : SymbolQueryRole) (old name : ByteArray) :
    Option (PLift (oneSource role = true ∧ (role.declaration.isSome = true ∨ role.answers old = .ok [role.refs[1]!]) ∧
      ∀ query, (realizeOne role name).answers query =
        .ok (if name == query then [role.refs[1]!] else []))) :=
  if profile : oneSource role = true then
   if eligible : role.eligible 1 = true then
    match original : role.indices old with
    | .ok [1] => some ⟨profile, Or.inr (source_useful role old name eligible original).1,
        realizeOne_answers role eligible name⟩
    | _ => if selected : role.declaration.isSome = true then
        some ⟨profile, Or.inl selected, realizeOne_answers role eligible name⟩ else none
   else none
  else none

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let src ← IO.FS.readBinFile file
  let some source ← IO.ofExcept (pathNameSource src) | return 3
  let roles ← IO.ofExcept (source.queryRoles src)
  for r in roles do
    let some old := r.names[1]?.bind id | return 4
    let wanted := if r.declaration.isSome then "changed".toUTF8 else old
    unless (qualify r old wanted).isSome do throw (IO.userError "source not useful")
  IO.println s!"{roles.size} actual original roles carry constructed all-query proofs"
  return 0
