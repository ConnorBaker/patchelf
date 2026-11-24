import Resources
open Editor Header Subscriptions

def schedule (root : System.FilePath) (label : String) : IO Writes := do
  let lines := (← IO.FS.readFile (root / label)).splitOn "\n"
  lines.filterMapM fun l => do
    let [pos,i] := l.splitOn " " | return none
    return some (pos.toNat!,← IO.FS.readBinFile (root / s!"{label}-{i}.bin"))

def main (args : List String) : IO Unit := do
  let [src,target,dir] := args | throw <| IO.userError "source, target, journal"
  let b ← IO.FS.readBinFile src
  let wanted ← IO.FS.readBinFile target
  let (_,(_,ss)) ← IO.ofExcept (readDirectory b)
  let some d := ss.find? (·.kind == 6) | throw <| IO.userError "no DYNAMIC"
  let some v := ss.find? (·.kind == 0x6ffffffe) | throw <| IO.userError "no GNU version requirement"
  let ds ← IO.ofExcept (enroll b ss ⟨d.va,d.file.len⟩ (some d))
  let vs ← IO.ofExcept (enroll b ss ⟨v.va,v.file.len⟩ none)
  let first ← schedule dir "move"
  let second ← schedule dir "replace"
  let alias ← schedule dir "alias"
  for (label,ws) in [("move",first),("compound",first ++ second),("alias",alias)] do
    if label == "compound" && emit b ws != wanted then throw <| IO.userError "schedule differs from actual publication"
    let some ⟨tabs,proof⟩ := Wheel.projectedDirectory b ws | throw <| IO.userError "directory resource refused"
    let passed := (ds++vs).map fun k => (retained b ws k tabs proof).isSome
    IO.println s!"{label}: {ws.length} writes; {passed.count true}/{passed.length} original symbol slices qualified"
    let keys := ds++vs
    unless (keys.zip passed).all (fun (key,admitted) =>
        admitted == (label != "alias" || key.name != "seen_soname".toUTF8)) do
      throw <| IO.userError "wrong admitted symbol scope"
