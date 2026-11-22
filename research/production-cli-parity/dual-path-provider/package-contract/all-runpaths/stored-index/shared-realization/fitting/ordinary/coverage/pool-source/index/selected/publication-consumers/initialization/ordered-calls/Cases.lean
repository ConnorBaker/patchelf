import InitCalls
open InitCalls

example : entries #[] 0 = .ok ⟨[],[]⟩ := rfl
example : entries #[(25,8),(27,0)] 0 = .ok ⟨[],[]⟩ := rfl
example : entries #[(25,0)] 0 = .error "expected one call array size" := rfl

def main (paths : List String) : IO Unit := do
  for arg in paths do
    let [path, one, two] := arg.splitOn ";" | throw (IO.userError "expected file;first;second")
    let some a := one.toNat? | throw (IO.userError "invalid first PC")
    let some b := two.toNat? | throw (IO.userError "invalid second PC")
    match observe (← IO.FS.readBinFile path) with
    | .error e => IO.println s!"{path}\terror\t{e}"
    | .ok worlds =>
      let profiles := worlds.flatMap Prod.snd
      let some first := profiles.head? | throw (IO.userError "empty observation")
      unless profiles.all (· == first) do throw (IO.userError "fixture roles disagree")
      let digits := first.map fun pc => if pc == a then 1 else if pc == b then 2 else 0
      let (opened, closed) := digits.run (fun n d => 10*n+d) 0 0
      IO.println s!"{path}\tok\t{profiles.length}\t{first.init}\t{first.fini}\t{opened},{closed}"
