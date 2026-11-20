import Patchelf.Elf.MappedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.MappedRequirements
def previous (s : Source) (pairs : List Names) :=
  (s.objectData,s.names.map (Array.map fun (tag,name) => (tag,if tag == 1 then StoredNeeded.rename pairs name else name)),
   MappedRequirements.meaning (s.roles.map (·.requirements)) pairs,
   MappedDefinitions.meaning (s.roles.map (·.definitions)), s.roles.map (·.symbols.exports),
   s.roles.map fun r => r.symbols.table?.map (VersionReference.bindings s.view.format
     (r.requirements.map fun e => (e.provider,e.requirement.2)) pairs (!(r.dynamic.2.any (·.1 == 0x6ffffffc)))))



@[noinline] def price (v : MappedRequirements.Value) : Nat := Id.run do
  let (objects,strings,requirements,definitions,exports,imports) := v
  let mut total := objects.length+definitions.length+exports.length
  for rows in strings do
    for (_,name) in rows do total := total+name.size
  for rs in requirements do
    for (provider,_,aux) in rs do total := total+provider.size+aux.length
  for group in imports do
    for b in group.getD [] do
      match b with
      | .imported r => total := total+r.provider.size
      | .exact raw selected => total := total+raw+(selected.map (·.provider.size)).getD 0
  return total

@[noinline] def trial (source : Source) (saved : MappedRequirements.Value) (mode reps : Nat) : IO Unit := do
  let mut total := 0
  let t ← IO.monoNanosNow
  for i in [:reps] do
    let name := if i%2 == 0 then "other.so".toUTF8 else "longnewname.so".toUTF8
    let pairs := [("libchoice.so".toUTF8,name)]
    let v := if mode == 0 then previous source pairs
      else if mode == 1 then source.meaning pairs else mapNames (rename pairs) saved
    total := total + price v
  IO.println s!"{mode} {reps} {(← IO.monoNanosNow)-t} {total}"

def main (args : List String) : IO Unit := do
  let [path,count] := args | throw (IO.userError "input iterations")
  let some s ← IO.ofExcept (elect (← IO.FS.readBinFile path)) | throw (IO.userError "not i386")
  let saved := s.value
  for mode in [0,1,2,2,1,0,1,0,2] do trial s saved mode count.toNat!
