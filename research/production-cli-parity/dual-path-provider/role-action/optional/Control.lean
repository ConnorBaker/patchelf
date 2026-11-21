import Parametric
open Patchelf.Elf ClassView Patchelf.CLI MappedPathSet
def check (file : String) (duplicate : Bool) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "unexpected profile"
  unless PathOccurrences.multiple s == duplicate do throw <| IO.userError "multiplicity"
  let absent := file == "absent.so"
  if file == "unread-path.so" then
    unless s.linked.any (fun r => r.strings.any (fun (k,n) => pathTag k && n.isNone)) do
      throw <| IO.userError "missing unread original path"
  for force in [false,true] do
    for raw in ["newpath".toUTF8,ByteArray.empty,⟨#[0,120]⟩,⟨#[97,0,98]⟩] do
      let goal ← IO.ofExcept (PathOccurrences.goal src s raw force)
      let old ← IO.ofExcept (ParametricRole.Old.goal src s raw force)
      unless old == goal do throw <| IO.userError "old/new goals"
      let single := requestMeaning s.meaning (InterpSection.visible raw) force raw.isEmpty
      unless (single == goal) == !duplicate do throw <| IO.userError "singleton test"
      if absent then
        let path := paths (goal.linked[0]?.getD #[])
        unless path.size == (if raw.isEmpty then 0 else 1) do throw <| IO.userError "present empty"
  IO.println s!"{file}: linked={s.linked.size}, worlds={s.worlds.length}, eight requests"
def main : IO Unit := do
  for f in ["libfixture.so","absent.so","unread-path.so"] do check f false
  for f in ["15-29.so","29-15.so"] do check f true
  let src ← IO.FS.readBinFile "unread-needed.so"
  match pathNameSource src with
  | .error "invalid retained dynamic string" => IO.println "unreadable NEEDED refused at original reader"
  | _ => throw <| IO.userError "expected original reader refusal"
  let v := (observePathRole (#[(1,none),(29,some "old".toUTF8)] : PathStrings)).setPath 15 (some ByteArray.empty) false
  unless v.retained == #[(1,none)] && v.paths == #[(15,some ByteArray.empty)] do throw <| IO.userError "lost None"
