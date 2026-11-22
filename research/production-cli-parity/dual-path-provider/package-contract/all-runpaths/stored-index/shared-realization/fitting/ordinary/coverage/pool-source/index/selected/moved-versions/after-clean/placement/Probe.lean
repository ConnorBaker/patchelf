import PlacementAt
open Patchelf Elf ClassView MappedPathSet

private def inspectPair (src out : ByteArray) (s t : PathNameSource) : Except String String := do
  let d ← PathVersionNeeds.atSource src s
  let e ← PathVersionNeeds.atSource out t
  let a ← PathVersionNeeds.importsAt src s d
  let b ← PathVersionNeeds.importsAt out t e
  let mut counts : List (Nat × Nat × Array Nat) := []
  for ((_,xs),(_,ys)) in a.zip b do
    for (x,y) in xs.zip ys do
      let diff := (x.zip y).filter (fun (l,r) => !(l == r))
      counts := (x.size,y.size,diff.map (·.1.2.2.1))::counts
  return s!"version-demands={d==e} role-counts-and-differing-symbol-indices={counts}"

def main (args : List String) : IO Unit := do
  let [source, displacement, destination] := args | throw (IO.userError "source displacement destination")
  let src ← IO.FS.readBinFile source
  let raw := "$ORIGIN/../lib".toUTF8
  let some reserve := displacement.toNat? | throw (IO.userError "bad reserve")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
  let limits := s.worlds.map fun (page,roles) =>
    (page,roles.map fun (r : PathNameRole) => (r.uses.size,r.uses.foldl (fun bound (u : PathVersionNeeds.Use) => max bound (2*(u.2.2+1))) 0))
  IO.println s!"source-supported={supported s true} original-relocation-versym-limits={limits}"
  let moved ← IO.ofExcept (atDemand reserve src s raw true)
  let some t ← IO.ofExcept (pathNameSource moved) | throw (IO.userError "moved roles")
  IO.println s!"middle-supported={supported t true}"
  let out ← IO.ofExcept (MappedPathSet.cleanup src s moved (moved := true))
  let some fresh ← IO.ofExcept (pathNameSource out) | throw (IO.userError "final roles")
  IO.println (← IO.ofExcept (inspectPair src out s fresh))
  IO.println s!"requested-and-retained={repr ((check src s raw true out).map (fun _ => ()))}"
  IO.println s!"counted-text={retainsCounted fresh raw}"
  IO.FS.writeBinFile destination out
