import Subscriptions
open Editor Header Subscriptions

def main (args : List String) : IO Unit := do
  let (src :: rest) := args | throw <| IO.userError "source and target files"
  let b ← IO.FS.readBinFile src
  let (_,(_,ss)) ← IO.ofExcept (readDirectory b)
  let some d := ss.find? (·.kind == 6) | throw <| IO.userError "no DYNAMIC"
  let some v := ss.find? (·.kind == 0x6ffffffe) | throw <| IO.userError "no GNU version requirement"
  let fixed ← IO.ofExcept (enroll b ss ⟨d.va,d.file.len⟩ (some d))
  let version ← IO.ofExcept (enroll b ss ⟨v.va,v.file.len⟩ none)
  for path in src :: rest do
    let out ← IO.FS.readBinFile path
    let (_,(_,rows)) ← IO.ofExcept (readDirectory out)
    let some dyn := rows.find? (·.kind == 6) | throw <| IO.userError "missing final DYNAMIC"
    let active ← IO.ofExcept (enroll out rows ⟨dyn.va,dyn.file.len⟩ (some dyn))
    IO.println s!"{path.splitOn "/" |>.getLast!} active={active.length}"
    for k in fixed++version do
      let label := (String.fromUTF8? k.name).getD "?"
      match observe out k with
      | .ok (a,bs) => IO.println s!"{label} kind={k.kind} va={a.pos} size={a.len} bytes={bs.data}"
      | .error e => IO.println s!"{label} kind={k.kind} error={e}"
