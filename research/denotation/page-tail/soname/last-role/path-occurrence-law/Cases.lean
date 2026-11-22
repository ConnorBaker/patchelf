import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView Patchelf.CLI

def role (f : Format) (rows dormant : Array (Nat × Nat)) (req : ByteArray) (force owner : Bool) :
    Except String (Array (Nat × Option String)) := do
  let pool := "\x00first\x00long\x00A\x00B\x00".toUTF8
  let table := rows ++ #[(0,89)] ++ dormant
  let mut src := ByteArray.mk (Array.replicate (table.size*f.dynamic.size) 0)
  for ((k,n),i) in table.zipIdx do
    src ← f.put src f.dynamic (i*f.dynamic.size) .tag k
    src ← f.put src f.dynamic (i*f.dynamic.size) .value n
  let a : Span := ⟨0,src.size⟩
  let sections := if owner then #[⟨0,6,a,0,0⟩] else #[]
  let v : View := ⟨f,3,0,a,a,a,sections,#[]⟩
  let active ← f.rows src a
  let r : PathNameRole := ⟨a,0,[],active,pool,#[],← pathRoleStrings pool active,#[]⟩
  return (← PathOccurrences.roleGoal src v r true req force).map fun (tag,s) => (tag,s.bind String.fromUTF8?)

def main : IO Unit := do
  let rows := #[(14,12),(15,1),(14,14),(29,7)]
  let candidates := [("short",rows,#[],"X",false,true),("long",rows,#[],"wider",false,true),
    ("dormant alias",rows,#[(1,8)],"X",false,true),("forced",rows,#[(1,8)],"wider",true,true),
    ("same",rows,#[(1,8)],"long",false,true),("no owner",rows,#[],"wider",false,false),
    ("empty absent",#[(14,12),(14,14)],#[],"",false,true),
    ("fresh absent",#[(14,12),(14,14)],#[],"wider",true,true),
    ("duplicate",#[(29,1),(14,14),(29,7)],#[],"fresh",true,true)]
  for (label,rs,hidden,text,force,owner) in candidates do
    let run := fun f => reprStr (role f rs hidden text.toUTF8 force owner)
    let first := run ⟨true,false⟩
    for f in [Format.mk false false,⟨false,true⟩,⟨true,true⟩] do
      unless run f == first do throw (IO.userError "class or endianness differed")
    IO.println s!"{label} {first}"
