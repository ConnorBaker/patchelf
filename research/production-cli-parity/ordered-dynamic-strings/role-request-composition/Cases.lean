import Compose
open Patchelf.Elf Patchelf.Elf.ClassView
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def b := String.toUTF8
def absent : PathRoleValue := ⟨#[(1,b "a"),(14,b "soname")],#[]⟩
def present : PathRoleValue := ⟨absent.retained,#[(29,b "old")]⟩
def duplicates : PathRoleValue := ⟨absent.retained,#[(29,b "old"),(15,b "other")]⟩
def main : IO Unit := do
  let olds := [absent,present,duplicates]
  let reqs := none :: ([15,29].flatMap fun tag => [some (tag,b ""),some (tag,b "x"),some (tag,⟨#[0,120]⟩)])
  let renames := [[],[(b "a",b "b")],[(b "a",b "first"),(b "a",b "last")]]
  let mut count := 0
  for old in olds do
    for req in reqs do
      for names in renames do
        unless (old.request req []).request req names == old.request req names do
          throw (IO.userError "same-request composition failed")
        count := count+1
  unless (absent.request (some (29,b "")) []).paths.isEmpty do throw (IO.userError "absent empty changed")
  unless (present.request (some (29,b "")) []).paths == #[(29,b "")] do throw (IO.userError "present empty changed")
  unless (duplicates.request (some (15,b "x")) []).paths == #[(15,b "x")] do throw (IO.userError "duplicates not collapsed")
  let first := some (29,b "x"); let last := some (29,b "")
  let differs := (absent.request first []).request last [] != absent.request last []
  let removed := (present.request none []).request last [] != present.request last []
  let counted := (absent.request (some (29,⟨#[0,120]⟩)) []).request last [] != absent.request last []
  let renamed := (absent.request first [(b "a",b "b")]).request first [(b "b",b "c")] != absent.request first [(b "b",b "c")]
  unless differs && removed && counted && renamed do throw (IO.userError "missing generalization counterexample")
  IO.println s!"{count} exact-request composition cases PASS; absent/present-empty/duplicates PASS"
  IO.println "4 negative generalizations PASS: differing SET+empty, remove+empty, counted-visible-empty, renamed-first"
